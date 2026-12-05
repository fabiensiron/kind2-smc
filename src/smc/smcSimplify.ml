(* Conservative partial evaluator for SMC traces. *)

type stats = {
  mutable substitutions : int;
  mutable constant_folds : int;
  mutable rewrites : int;
  mutable pruned_ites : int;

  (* Profiling. *)
  mutable calls : int;
  mutable vars : int;
  mutable apps : int;

  mutable uf_unfoldings : int;
  mutable ite_nodes : int;

  mutable rebuilt_terms : int;

  mutable uf_subst_time : float;
}

type truth =
  | True
  | False
  | Unknown of Term.t



type profile = {
  mutable total : float;

  mutable simplify : float;
  mutable dependencies : float;

  mutable constraints_created : int;
  mutable evaluations : int;
  mutable bindings_learned : int;

  mutable wake_requests : int;
  mutable enqueues : int;
  mutable max_queue_size : int;
}

type fixpoint_result =
  | Infeasible
  | Fixed_point of {
      model : Model.t;
      residual : Term.t list;
      evaluations : int;
      learned : int;
      profile : profile;
      stats : stats;
    }

let empty_profile () = {
  total = 0.;

  simplify = 0.;
  dependencies = 0.;

  constraints_created = 0;
  evaluations = 0;
  bindings_learned = 0;

  wake_requests = 0;
  enqueues = 0;
  max_queue_size = 0;
}

let timed add_time f =
  let start =
    Unix.gettimeofday ()
  in

  Fun.protect
    ~finally:(fun () ->
        let elapsed =
          Unix.gettimeofday () -. start
        in
        add_time elapsed)
    f

(* -------------------------------------------------------------------------- *)
(* Statistics                                                                 *)
(* -------------------------------------------------------------------------- *)

let empty_stats () =
  {
    substitutions = 0;
    constant_folds = 0;
    rewrites = 0;
    pruned_ites = 0;

    calls = 0;
    vars = 0;
    apps = 0;

    uf_unfoldings = 0;
    ite_nodes = 0;

    rebuilt_terms = 0;

    uf_subst_time = 0.;
  }


let constant_fold stats =
  stats.constant_folds <- stats.constant_folds + 1


let rewrite stats =
  stats.rewrites <- stats.rewrites + 1


(* -------------------------------------------------------------------------- *)
(* Constants                                                                  *)
(* -------------------------------------------------------------------------- *)

let is_true term =
  Term.equal term Term.t_true


let is_false term =
  Term.equal term Term.t_false


let bool_value term =
  if Term.is_bool term then
    Some (Term.bool_of_term term)
  else
    None


let is_int_type ty =
  Type.is_int ty
  || Type.is_int_range ty
  || Type.is_enum ty


let numeral_value term =
  if Term.is_numeral term then
    Some (Term.numeral_of_term term)
  else
    None


let decimal_value term =
  if Term.is_decimal term then
    Some (Term.decimal_of_term term)
  else
    None


let is_zero term =
  match numeral_value term, decimal_value term with
  | Some n, _ ->
    Numeral.equal n Numeral.zero

  | _, Some d ->
    Decimal.equal d Decimal.zero

  | _ ->
    false


let is_one term =
  match numeral_value term, decimal_value term with
  | Some n, _ ->
    Numeral.equal n Numeral.one

  | _, Some d ->
    Decimal.equal d Decimal.one

  | _ ->
    false


let zero_of_type ty =
  if Type.is_real ty then
    Term.mk_dec Decimal.zero
  else
    Term.mk_num Numeral.zero


let one_of_type ty =
  if Type.is_real ty then
    Term.mk_dec Decimal.one
  else
    Term.mk_num Numeral.one


(** Values that we are willing to insert into the propagation model.

    This restriction is intentional. In particular, arbitrary ground
    expressions are not considered values here. *)
let is_ground_scalar_value term =
  Term.is_bool term
  || Term.is_numeral term
  || Term.is_decimal term
  || Term.is_bitvector term


(** Constants whose syntactic equality is enough to decide semantic
    equality.

    We deliberately exclude uninterpreted constants. *)
let is_builtin_constant term =
  is_ground_scalar_value term


let rec all_equal = function
  | []
  | [_] ->
    true

  | a :: (b :: _ as tl) ->
    Term.equal a b && all_equal tl


(* -------------------------------------------------------------------------- *)
(* Term reconstruction                                                        *)
(* -------------------------------------------------------------------------- *)

let rebuild stats symbol args =
  stats.rebuilt_terms <- stats.rebuilt_terms + 1;
  Term.mk_app symbol args


let rebuild_if_changed stats original symbol args args' =
  stats.rebuilt_terms <- stats.rebuilt_terms + 1;
  Term.mk_app symbol args'
  (*if
    List.length args = List.length args'
    && List.for_all2 Term.equal args args'
  then
    original
  else
    rebuild symbol args' *)


(* -------------------------------------------------------------------------- *)
(* Lists of constants                                                         *)
(* -------------------------------------------------------------------------- *)

let all_numerals args =
  List.for_all Term.is_numeral args


let all_decimals args =
  List.for_all Term.is_decimal args


let numerals args =
  List.map Term.numeral_of_term args


let decimals args =
  List.map Term.decimal_of_term args


(* -------------------------------------------------------------------------- *)
(* Conservative arithmetic                                                    *)
(* -------------------------------------------------------------------------- *)

let eval_plus stats args =
  match args with
  | [] ->
    assert false

  | _ when all_numerals args ->
    constant_fold stats;

    Term.mk_num
      (List.fold_left
         Numeral.( + )
         Numeral.zero
         (numerals args))

  | _ when all_decimals args ->
    constant_fold stats;

    Term.mk_dec
      (List.fold_left
         Decimal.( + )
         Decimal.zero
         (decimals args))

  | first :: _ ->
    (* Only remove the neutral element. *)
    let args' =
      List.filter
        (fun arg -> not (is_zero arg))
        args
    in

    begin
      match args' with
      | [] ->
        rewrite stats;
        zero_of_type (Term.type_of_term first)

      | [arg] ->
        rewrite stats;
        arg

      | _ ->
        Term.mk_plus args'
    end


let eval_times stats args =
  match args with
  | [] ->
    assert false

  | first :: _ when List.exists is_zero args ->
    (* Absorbing element. *)
    rewrite stats;
    zero_of_type (Term.type_of_term first)

  | _ when all_numerals args ->
    constant_fold stats;

    Term.mk_num
      (List.fold_left
         Numeral.( * )
         Numeral.one
         (numerals args))

  | _ when all_decimals args ->
    constant_fold stats;

    Term.mk_dec
      (List.fold_left
         Decimal.( * )
         Decimal.one
         (decimals args))

  | first :: _ ->
    (* Only remove the neutral element. *)
    let args' =
      List.filter
        (fun arg -> not (is_one arg))
        args
    in

    begin
      match args' with
      | [] ->
        rewrite stats;
        one_of_type (Term.type_of_term first)

      | [arg] ->
        rewrite stats;
        arg

      | _ ->
        Term.mk_times args'
    end


let eval_minus stats args =
  match args with
  | [] ->
    assert false

  | [arg] when Term.is_numeral arg ->
    constant_fold stats;
    Term.mk_num Numeral.(~- (Term.numeral_of_term arg))

  | [arg] when Term.is_decimal arg ->
    constant_fold stats;
    Term.mk_dec Decimal.(~- (Term.decimal_of_term arg))

  | _ when all_numerals args ->
    begin
      match numerals args with
      | [] ->
        assert false

      | first :: rest ->
        constant_fold stats;

        Term.mk_num
          (List.fold_left
             Numeral.( - )
             first
             rest)
    end

  | _ when all_decimals args ->
    begin
      match decimals args with
      | [] ->
        assert false

      | first :: rest ->
        constant_fold stats;

        Term.mk_dec
          (List.fold_left
             Decimal.( - )
             first
             rest)
    end

  | [left; right] when Term.equal left right ->
    rewrite stats;
    zero_of_type (Term.type_of_term left)

  | first :: rest ->
    (* x - 0 - 0 -> x *)
    let rest' =
      List.filter
        (fun arg -> not (is_zero arg))
        rest
    in

    begin
      match rest' with
      | [] ->
        if rest = [] then
          Term.mk_minus [first]
        else begin
          rewrite stats;
          first
        end

      | _ ->
        Term.mk_minus (first :: rest')
    end


let eval_real_div stats args =
  match args with
  | []
  | [_] ->
    Term.mk_div args

  | _ when all_decimals args ->
    begin
      match decimals args with
      | []
      | [_] ->
        assert false

      | first :: rest ->
        (* Never invent a value for division by zero. *)
        if List.exists (Decimal.equal Decimal.zero) rest then
          Term.mk_div args

        else begin
          constant_fold stats;

          Term.mk_dec
            (List.fold_left
               Decimal.( / )
               first
               rest)
        end
    end

  | first :: rest ->
    (* x / 1 / 1 -> x *)
    let rest' =
      List.filter
        (fun arg -> not (is_one arg))
        rest
    in

    begin
      match rest' with
      | [] ->
        rewrite stats;
        first

      | _ ->
        Term.mk_div (first :: rest')
    end


let eval_int_div stats args =
  match args with
  | []
  | [_] ->
    Term.mk_intdiv args

  | _ when all_numerals args ->
    begin
      match numerals args with
      | []
      | [_] ->
        assert false

      | first :: rest ->
        if List.exists (Numeral.equal Numeral.zero) rest then
          Term.mk_intdiv args

        else begin
          constant_fold stats;

          Term.mk_num
            (List.fold_left
               Numeral.( / )
               first
               rest)
        end
    end

  | first :: rest ->
    let rest' =
      List.filter
        (fun arg -> not (is_one arg))
        rest
    in

    begin
      match rest' with
      | [] ->
        rewrite stats;
        first

      | _ ->
        Term.mk_intdiv (first :: rest')
    end


let eval_mod stats args =
  match args with
  | [left; right] ->
    begin
      match numeral_value left, numeral_value right with
      | Some n, Some m
        when not (Numeral.equal m Numeral.zero) ->
        constant_fold stats;
        Term.mk_num Numeral.(n mod m)

      | _, Some m
        when Numeral.equal m Numeral.one ->
        rewrite stats;
        Term.mk_num Numeral.zero

      | _ ->
        Term.mk_mod left right
    end

  | _ ->
    assert false


let eval_abs stats args =
  match args with
  | [arg] ->
    begin
      match numeral_value arg, decimal_value arg with
      | Some n, _ ->
        constant_fold stats;
        Term.mk_num (Numeral.abs n)

      | _, Some d ->
        constant_fold stats;
        Term.mk_dec (Decimal.abs d)

      | _ ->
        Term.mk_abs arg
    end

  | _ ->
    assert false


let eval_to_real stats args =
  match args with
  | [arg] ->
    begin
      match numeral_value arg with
      | Some n ->
        constant_fold stats;

        Term.mk_dec
          (Decimal.of_big_int
             (Numeral.to_big_int n))

      | None ->
        Term.mk_to_real arg
    end

  | _ ->
    assert false


let eval_to_int stats args =
  match args with
  | [arg] ->
    begin
      match decimal_value arg with
      | Some d ->
        constant_fold stats;

        Term.mk_num
          (Numeral.of_big_int
             (Decimal.to_big_int d))

      | None when is_int_type (Term.type_of_term arg) ->
        rewrite stats;
        arg

      | None ->
        Term.mk_to_int arg
    end

  | _ ->
    assert false


(* -------------------------------------------------------------------------- *)
(* Relations                                                                  *)
(* -------------------------------------------------------------------------- *)

let rec chain relation = function
  | []
  | [_] ->
    true

  | left :: (right :: _ as rest) ->
    relation left right
    && chain relation rest


let eval_relation stats symbol args =
  match Symbol.node_of_symbol symbol, args with

  (* Syntactic equality. *)
  | `EQ, _
    when all_equal args ->
    rewrite stats;
    Term.t_true

  | (`LEQ | `GEQ), [left; right]
    when Term.equal left right ->
    rewrite stats;
    Term.t_true

  | (`LT | `GT), [left; right]
    when Term.equal left right ->
    rewrite stats;
    Term.t_false

  (* Fully concrete equality. *)
  | `EQ, _
    when args <> []
         && List.for_all is_builtin_constant args ->
    constant_fold stats;
    Term.mk_bool (all_equal args)

  (* Fully concrete integer relation. *)
  | relation, _
    when all_numerals args ->
    let values = numerals args in

    let result =
      match relation with
      | `LEQ ->
        chain Numeral.( <= ) values

      | `LT ->
        chain Numeral.( < ) values

      | `GEQ ->
        chain Numeral.( >= ) values

      | `GT ->
        chain Numeral.( > ) values

      | _ ->
        assert false
    in

    constant_fold stats;
    Term.mk_bool result

  (* Fully concrete real relation. *)
  | relation, _
    when all_decimals args ->
    let values = decimals args in

    let result =
      match relation with
      | `LEQ ->
        chain Decimal.( <= ) values

      | `LT ->
        chain Decimal.( < ) values

      | `GEQ ->
        chain Decimal.( >= ) values

      | `GT ->
        chain Decimal.( > ) values

      | _ ->
        assert false
    in

    constant_fold stats;
    Term.mk_bool result

  | _ ->
    rebuild stats symbol args


(* -------------------------------------------------------------------------- *)
(* Local evaluator                                                            *)
(* -------------------------------------------------------------------------- *)

let rec simplify_term stats uf_defs model term =
  stats.calls <- stats.calls + 1;
  match Term.destruct term with

  (* ---------------------------------------------------------------------- *)
  (* Variable substitution                                                   *)
  (* ---------------------------------------------------------------------- *)

  | Term.T.Var var ->
    stats.vars <- stats.vars + 1;
    begin
      match Var.VarHashtbl.find_opt model var with
      | Some (Model.Term value)
        when is_ground_scalar_value value ->
        stats.substitutions <- stats.substitutions + 1;
        value

      | Some (Model.Term _)
      | Some (Model.Lambda _)
      | Some (Model.Map _)
      | None ->
        (* Critical SMC property:
           an unknown variable stays unknown. *)
        Term.mk_var var
    end


  (* ---------------------------------------------------------------------- *)
  (* Constants are already simplified.                                      *)
  (* ---------------------------------------------------------------------- *)

  | Term.T.Const symbol ->
    Term.mk_const symbol


  (* ---------------------------------------------------------------------- *)
  (* Applications                                                           *)
  (* ---------------------------------------------------------------------- *)

  | Term.T.App (symbol, args) ->
    stats.apps <- stats.apps + 1;
    begin
      match Symbol.node_of_symbol symbol, args with
      (* ------------------------------------------------------------------ *)
      (* UF                                                                 *)
      (* ------------------------------------------------------------------ *)

      | `UF uf_symbol, _ when List.mem_assq uf_symbol uf_defs ->
        stats.uf_unfoldings <- stats.uf_unfoldings + 1;

        let formals, body =
          List.assq uf_symbol uf_defs
        in

        let args' =
          List.map
            (simplify_term stats uf_defs model)
            args
        in

        let subst =
          List.combine formals args'
        in

        let start =
          Unix.gettimeofday ()
        in

        let instantiated_body =
          Term.apply_subst subst body
        in

        stats.uf_subst_time <-
          stats.uf_subst_time
          +. (Unix.gettimeofday () -. start);

        simplify_term
          stats
          uf_defs
          model
          instantiated_body


      (* ------------------------------------------------------------------ *)
      (* ITE                                                                *)
      (* ------------------------------------------------------------------ *)

      | `ITE, [condition; left; right] ->
        stats.ite_nodes <- stats.ite_nodes + 1;

        let condition' =
          simplify_term stats uf_defs model condition
        in

        if is_true condition' then begin
          stats.pruned_ites <- stats.pruned_ites + 1;
          simplify_term stats uf_defs model left
        end

        else if is_false condition' then begin
          stats.pruned_ites <- stats.pruned_ites + 1;
          simplify_term stats uf_defs model right
        end

        else
          let left' =
            simplify_term stats uf_defs model left
          in

          let right' =
            simplify_term stats uf_defs model right
          in

          if Term.equal left' right' then begin
            rewrite stats;
            left'
          end

          else
            Term.mk_ite condition' left' right'


      (* ------------------------------------------------------------------ *)
      (* NOT                                                                *)
      (* ------------------------------------------------------------------ *)

      | `NOT, [arg] ->
        let arg' =
          simplify_term stats uf_defs model arg
        in

        begin
          match bool_value arg' with
          | Some value ->
            constant_fold stats;
            Term.mk_bool (not value)

          | None ->
            begin
              match Term.destruct arg' with
              | Term.T.App (nested_symbol, [nested_arg])
                when Symbol.node_of_symbol nested_symbol = `NOT ->
                rewrite stats;
                nested_arg

              | _ ->
                Term.mk_not arg'
            end
        end


      (* ------------------------------------------------------------------ *)
      (* AND                                                                *)
      (* ------------------------------------------------------------------ *)

      | `AND, _ ->
        let rec aux acc = function
          | [] ->
            begin
              match List.rev acc with
              | [] ->
                Term.t_true

              | [arg] ->
                rewrite stats;
                arg

              | args' ->
                Term.mk_and args'
            end

          | arg :: rest ->
            let arg' =
              simplify_term stats uf_defs model arg
            in

            if is_false arg' then begin
              rewrite stats;
              Term.t_false
            end

            else if is_true arg' then begin
              rewrite stats;
              aux acc rest
            end

            else
              aux (arg' :: acc) rest
        in

        aux [] args


      (* ------------------------------------------------------------------ *)
      (* OR                                                                 *)
      (* ------------------------------------------------------------------ *)

      | `OR, _ ->
        let rec aux acc = function
          | [] ->
            begin
              match List.rev acc with
              | [] ->
                Term.t_false

              | [arg] ->
                rewrite stats;
                arg

              | args' ->
                Term.mk_or args'
            end

          | arg :: rest ->
            let arg' =
              simplify_term stats uf_defs model arg
            in

            if is_true arg' then begin
              rewrite stats;
              Term.t_true
            end

            else if is_false arg' then begin
              rewrite stats;
              aux acc rest
            end

            else
              aux (arg' :: acc) rest
        in

        aux [] args


      (* ------------------------------------------------------------------ *)
      (* IMPLIES                                                            *)
      (*                                                                      *)
      (* Kind2's n-ary implication is                                       *)
      (*   a1 => ... => an                                                  *)
      (* equivalent to                                                      *)
      (*   !a1 || ... || !a(n-1) || an.                                    *)
      (* ------------------------------------------------------------------ *)

      | `IMPLIES, _ ->
        begin
          match List.rev args with
          | []
          | [_] ->
            let args' =
              List.map
                (simplify_term stats uf_defs model)
                args
            in

            rebuild_if_changed stats term symbol args args'

          | consequent :: reversed_antecedents ->
            let antecedents =
              List.rev reversed_antecedents
            in

            let rec simplify_antecedents acc = function
              | [] ->
                let consequent' =
                  simplify_term stats uf_defs model consequent
                in

                if is_true consequent' then begin
                  rewrite stats;
                  Term.t_true
                end

                else
                  begin
                    match List.rev acc with
                    | [] ->
                      rewrite stats;
                      consequent'

                    | antecedents' ->
                      Term.mk_implies
                        (antecedents' @ [consequent'])
                  end

              | antecedent :: rest ->
                let antecedent' =
                  simplify_term stats uf_defs model antecedent
                in

                if is_false antecedent' then begin
                  rewrite stats;
                  Term.t_true
                end

                else if is_true antecedent' then begin
                  rewrite stats;
                  simplify_antecedents acc rest
                end

                else
                  simplify_antecedents
                    (antecedent' :: acc)
                    rest
            in

            simplify_antecedents [] antecedents
        end


      (* ------------------------------------------------------------------ *)
      (* XOR                                                                *)
      (* ------------------------------------------------------------------ *)

      | `XOR, _ ->
        let args' =
          List.map
            (simplify_term stats uf_defs model)
            args
        in

        if List.for_all Term.is_bool args' then begin
          let value =
            List.fold_left
              (fun parity arg ->
                 parity <> Term.bool_of_term arg)
              false
              args'
          in

          constant_fold stats;
          Term.mk_bool value
        end

        else
          (* false xor x == x *)
          let args'' =
            List.filter
              (fun arg -> not (is_false arg))
              args'
          in

          begin
            match args'' with
            | [arg] ->
              rewrite stats;
              arg

            | _ ->
              Term.mk_xor args''
          end


      (* ------------------------------------------------------------------ *)
      (* Arithmetic                                                         *)
      (* ------------------------------------------------------------------ *)

      | `PLUS, _ ->
        List.map
          (simplify_term stats uf_defs model)
          args
        |> eval_plus stats


      | `TIMES, _ ->
        (* Short-circuit as soon as an argument becomes zero. *)
        let rec aux acc = function
          | [] ->
            eval_times stats (List.rev acc)

          | arg :: rest ->
            let arg' =
              simplify_term stats uf_defs model arg
            in

            if is_zero arg' then begin
              rewrite stats;
              zero_of_type (Term.type_of_term term)
            end

            else
              aux (arg' :: acc) rest
        in

        aux [] args


      | `MINUS, _ ->
        List.map
          (simplify_term stats uf_defs model)
          args
        |> eval_minus stats


      | `DIV, _ ->
        List.map
          (simplify_term stats uf_defs model)
          args
        |> eval_real_div stats


      | `INTDIV, _ ->
        List.map
          (simplify_term stats uf_defs model)
          args
        |> eval_int_div stats


      | `MOD, _ ->
        List.map
          (simplify_term stats uf_defs model)
          args
        |> eval_mod stats


      | `ABS, _ ->
        List.map
          (simplify_term stats uf_defs model)
          args
        |> eval_abs stats


      | `TO_REAL, _ ->
        List.map
          (simplify_term stats uf_defs model)
          args
        |> eval_to_real stats


      | `TO_INT, _ ->
        List.map
          (simplify_term stats uf_defs model)
          args
        |> eval_to_int stats


      (* ------------------------------------------------------------------ *)
      (* Relations                                                          *)
      (* ------------------------------------------------------------------ *)

      | (`EQ | `LEQ | `LT | `GEQ | `GT), _ ->
        let args' =
          List.map
            (simplify_term stats uf_defs model)
            args
        in

        eval_relation stats symbol args'

      (* ------------------------------------------------------------------ *)
      (* Everything else                                                    *)
      (*                                                                      *)
      (* Still recurse, because known variables may occur below operators    *)
      (* that we do not explicitly simplify.                                *)
      (*                                                                      *)
      (* The operator itself remains exactly the same.                       *)
      (* ------------------------------------------------------------------ *)

      | _ ->
        let args' =
          List.map
            (simplify_term stats uf_defs model)
            args
        in

        rebuild_if_changed
          stats
          term
          symbol
          args
          args'
    end


(* -------------------------------------------------------------------------- *)
(* Public local simplification                                                *)
(* -------------------------------------------------------------------------- *)

let simplify_with_stats uf_defs model term =
  let stats =
    empty_stats ()
  in

  let term' =
    simplify_term stats uf_defs model term
  in

  term', stats


let simplify uf_defs model term =
  fst (simplify_with_stats uf_defs model term)

(* Distribute lets once, with the UF's formals still free. eval_t resolves
   bound variables in their defining scope and shares the folded bindings.
   apply_subst later visits occurrences rather than distinct DAG nodes, so
   retain the compact body if removing lets would multiply that work. *)
let prepare_uf_body body =
  let exception Keep_original in
  let has_let = ref false and nodes = ref 0 in
  try
    ignore (Term.map (fun _ t ->
      incr nodes;
      (match Term.node_of_term t with
       | Term.T.Let _ -> has_let := true
       | Term.T.Exists _ | Term.T.Forall _ | Term.T.Annot _ ->
         raise Keep_original
       | _ -> ());
      t) body);
    if not !has_let then body
    else
      let budget = 8 * min !nodes (max_int / 8) in
      let add_size sum (_, child_size) =
        if child_size > budget - sum then raise Keep_original;
        sum + child_size
      in
      Term.eval_t (fun node children ->
        Term.construct node, List.fold_left add_size 1 children) body
      |> fst
  with Keep_original -> body

let prepare_uf_defs defs =
  List.map (fun (symbol, (args, body)) ->
    symbol, (args, prepare_uf_body body)) defs


let classify term =
  if is_true term then
    True

  else if is_false term then
    False

  else
    Unknown term


(* -------------------------------------------------------------------------- *)
(* Constraint flattening                                                      *)
(* -------------------------------------------------------------------------- *)

(** Flatten top-level conjunctions only.

    This is intentionally not a general Boolean normalization. *)
let rec collect_conjuncts acc term =
  if is_true term then
    acc

  else
    match Term.destruct term with
    | Term.T.App (symbol, args)
      when Symbol.node_of_symbol symbol = `AND ->
      List.fold_left
        collect_conjuncts
        acc
        args

    | _ ->
      term :: acc

(*
type simplify_constraints_result =
  | Constraints_infeasible
  | Constraints of Term.t list


let simplify_constraints stats uf_defs model constraints =
  let rec aux acc = function
    | [] ->
      Constraints (List.rev acc)

    | constraint_ :: rest ->
      let constraint' =
        simplify_term stats uf_defs model constraint_
      in

      if is_false constraint' then
        Constraints_infeasible

      else
        let acc' =
          collect_conjuncts acc constraint'
        in

        aux acc' rest
  in

  aux [] constraints
*)

(* -------------------------------------------------------------------------- *)
(* Binding extraction                                                        *)
(* -------------------------------------------------------------------------- *)

let binding_from_equality left right =
  if
    Term.is_free_var left
    && is_ground_scalar_value right
  then
    Some
      (Term.free_var_of_term left,
       right)

  else if
    Term.is_free_var right
    && is_ground_scalar_value left
  then
    Some
      (Term.free_var_of_term right,
       left)

  else
    None


let binding_of_constraint term =
  (* A bare Boolean variable used as a constraint means v = true. *)
  if
    Term.is_free_var term
    && Type.is_bool (Term.type_of_term term)
  then
    Some
      (Term.free_var_of_term term,
       Term.t_true)

  else
    match Term.destruct term with

    (* not v means v = false. *)
    | Term.T.App (symbol, [arg])
      when
        Symbol.node_of_symbol symbol = `NOT
        && Term.is_free_var arg
        && Type.is_bool (Term.type_of_term arg) ->
      Some
        (Term.free_var_of_term arg,
         Term.t_false)

    (* v = constant, or constant = v. *)
    | Term.T.App (symbol, [left; right])
      when Symbol.node_of_symbol symbol = `EQ ->
      binding_from_equality left right

    | _ ->
      None


type binding_update =
  | Binding_added
  | Binding_known
  | Binding_conflict


let add_binding model var value =
  match Var.VarHashtbl.find_opt model var with
  | None ->
    Var.VarHashtbl.add
      model
      var
      (Model.Term value);

    Binding_added

  | Some (Model.Term old_value) ->
    if Term.equal old_value value then
      Binding_known
    else
      Binding_conflict

  | Some (Model.Lambda _)
  | Some (Model.Map _) ->
    Binding_conflict


type learning_result =
  | Learning_conflict
  | Learning_stable
  | Learning_progress of int

exception Infeasible_trace

type work_item = {
  id : int;
  mutable term : Term.t;
  mutable active : bool;
  mutable queued : bool;

  (* Variables for which this item has already been registered. *)
  mutable watched : Var.VarSet.t;
}

type worklist = {
  model : Model.t;

  items : (int, work_item) Hashtbl.t;

  (* Variable -> constraints depending on that variable. *)
  watchers : int list Var.VarHashtbl.t;

  queue : int Queue.t;

  mutable next_id : int;
  mutable learned : int;
  mutable evaluations : int;
}

let enqueue profile work item =
  if item.active && not item.queued then begin
    item.queued <- true;
    Queue.add item.id work.queue;

    profile.enqueues <-
      profile.enqueues + 1;

    profile.max_queue_size <-
      max
        profile.max_queue_size
        (Queue.length work.queue)
(*    item.queued <- true;
      Queue.add item.id work.queue *)
  end

let wake_variable profile work var =
  match Var.VarHashtbl.find_opt work.watchers var with
  | None ->
    ()

  | Some ids ->
    List.iter
      (fun id ->
         profile.wake_requests <-
           profile.wake_requests + 1;
         match Hashtbl.find_opt work.items id with
         | None ->
           ()

         | Some item ->
           enqueue profile work item)
      ids

let register_dependencies profile work item =
  let vars =
    timed
      (fun dt ->
         profile.dependencies <-
           profile.dependencies +. dt)
      (fun () ->
         Term.vars_of_term item.term)
  in
(*  let vars =
    Term.vars_of_term item.term
    in *)

  Var.VarSet.iter
    (fun var ->
       if not (Var.VarSet.mem var item.watched) then begin
         let users =
           match Var.VarHashtbl.find_opt work.watchers var with
           | None ->
             []

           | Some users ->
             users
         in

         Var.VarHashtbl.replace
           work.watchers
           var
           (item.id :: users)
       end)
    vars;

  item.watched <-
    Var.VarSet.union item.watched vars

let rec add_constraint profile work term =
  if is_true term then
    ()

  else if is_false term then
    raise Infeasible_trace

  else
    match Term.destruct term with
    (* decompose conjunctions *)
    | Term.T.App (symbol, args)
      when Symbol.node_of_symbol symbol = `AND ->

      List.iter
        (add_constraint profile work)
        args

    | _ ->
      let id =
        work.next_id
      in

      work.next_id <- id + 1;

      profile.constraints_created <-
        profile.constraints_created + 1;

      let item = {
        id;
        term;
        active = true;
        queued = false;
        watched = Var.VarSet.empty;
      }
      in

      Hashtbl.add
        work.items
        id
        item;

      register_dependencies
        profile
        work
        item;

      enqueue
        profile
        work
        item

let process_item (profile: profile) stats uf_defs work item =
  item.queued <- false;

  if not item.active then
    ()

  else begin
    work.evaluations <-
      work.evaluations + 1;

    profile.evaluations <-
      profile.evaluations + 1;

    let term' =
      timed
        (fun dt ->
           profile.simplify <-
             profile.simplify +. dt)
        (fun () ->
           simplify_term
             stats
             uf_defs
             work.model
             item.term)
    in

    if is_false term' then
      raise Infeasible_trace

    else if is_true term' then
      item.active <- false

    else
      match Term.destruct term' with
      | Term.T.App (symbol, args)
        when Symbol.node_of_symbol symbol = `AND ->

        item.active <- false;

        List.iter
          (add_constraint profile work)
          args

      | _ ->
        begin
          match binding_of_constraint term' with
          | None ->
            item.term <- term';

            register_dependencies
              profile
              work
              item

          | Some (var, value) ->
            begin
              match add_binding work.model var value with
              | Binding_conflict ->
                raise Infeasible_trace

              | Binding_known ->
                item.active <- false

              | Binding_added ->
                item.active <- false;

                work.learned <-
                  work.learned + 1;

                profile.bindings_learned <-
                  profile.bindings_learned + 1;

                wake_variable
                  profile
                  work
                  var
            end
        end
  end

let drain profile stats uf_defs work =
  while not (Queue.is_empty work.queue) do
    let id =
      Queue.take work.queue
    in

    match Hashtbl.find_opt work.items id with
    | None ->
      ()

    | Some item ->
      process_item
        profile
        stats
        uf_defs
        work
        item
  done

let residual_of_worklist work =
  Hashtbl.fold
    (fun id item acc ->
       if item.active then
         (id, item.term) :: acc
       else
         acc)
    work.items
    []
  |> List.sort
    (fun (id1, _) (id2, _) ->
       Stdlib.compare id1 id2)
  |> List.map snd

(*
let learn_bindings model constraints =
  let learned =
    ref 0
  in

  let conflict =
    ref false
  in

  List.iter
    (fun constraint_ ->
       if not !conflict then
         match binding_of_constraint constraint_ with
         | None ->
           ()

         | Some (var, value) ->
           begin
             match add_binding model var value with
             | Binding_added ->
               incr learned

             | Binding_known ->
               ()

             | Binding_conflict ->
               conflict := true
           end)
    constraints;

  if !conflict then
    Learning_conflict

  else if !learned = 0 then
    Learning_stable

  else
    Learning_progress !learned
*)

(* -------------------------------------------------------------------------- *)
(* Final explicit substitution                                                *)
(* -------------------------------------------------------------------------- *)

let substitution_of_model model =
  Model.to_list model
  |> List.filter_map
       (fun (var, value) ->
          match value with
          | Model.Term term
            when is_ground_scalar_value term ->
            Some (var, term)

          | Model.Term _
          | Model.Lambda _
          | Model.Map _ ->
            None)


let apply_model model terms =
  let substitution =
    substitution_of_model model
  in

  List.map
    (Term.apply_subst substitution)
    terms


(* -------------------------------------------------------------------------- *)
(* Fixpoint                                                                   *)
(* -------------------------------------------------------------------------- *)

let specialize uf_defs input_model constraints =
  let profile =
    empty_profile ()
  in
  let start =
    Unix.gettimeofday ()
  in
  let stats =
    empty_stats ()
  in

  let work = {
    model = input_model;

    items = Hashtbl.create 251;
    watchers = Var.VarHashtbl.create 251;

    queue = Queue.create ();

    next_id = 0;
    learned = 0;
    evaluations = 0;
  }
  in

  try
    List.iter
      (fun constraint_ ->

         (* Add one temporal slice. *)
         add_constraint
           profile
           work
           constraint_;

         (* Completely propagate it before going to the next
            time instant. *)
         drain
           profile
           stats
           uf_defs
           work)
      constraints;

    let residual =
      residual_of_worklist work
    in
    profile.total <-
      Unix.gettimeofday () -. start;

    Fixed_point {
      model = work.model;
      residual;
      evaluations = work.evaluations;
      learned = work.learned;
      profile;
      stats;
    }

  with
  | Infeasible_trace ->
    profile.total <-
      Unix.gettimeofday () -. start;
    Infeasible

(*
let specialize uf_defs initial_model constraints =
  (* Do not modify the model supplied by the caller. *)
  let model =
    Model.of_list
      (Model.to_list initial_model)
  in

  let stats =
    empty_stats ()
  in

  let rec fixpoint rounds learned constraints =
    match simplify_constraints stats uf_defs model constraints with

    | Constraints_infeasible ->
      Infeasible

    | Constraints residual ->
      begin
        match learn_bindings model residual with

        | Learning_conflict ->
          Infeasible

        | Learning_progress newly_learned ->
          (* At least one variable gained a concrete value.
             The number of possible such variables is finite, so this
             iteration must eventually terminate. *)
          fixpoint
            (rounds + 1)
            (learned + newly_learned)
            residual

        | Learning_stable ->
          (* This explicit substitution is mostly defensive: every learned
             value should already have propagated during the previous round,
             but it guarantees substitution below any operator that the
             local evaluator merely preserved. *)
          let residual =
            apply_model model residual
          in

          (* Do one final cheap local simplification after substitution. *)
          begin
            match simplify_constraints stats uf_defs model residual with
            | Constraints_infeasible ->
              Infeasible

            | Constraints residual ->
              Fixed_point {
                model;
                residual;
                rounds = rounds + 1;
                learned;
              }
          end
      end
  in

  fixpoint 0 0 constraints
*)

(* -------------------------------------------------------------------------- *)
(* Residual formula                                                           *)
(* -------------------------------------------------------------------------- *)

let residual_term = function
  | [] ->
    Term.t_true

  | [term] ->
    term

  | terms ->
    Term.mk_and terms

let percentage part total =
  if total <= 0. then
    0.
  else
    100. *. part /. total

let log_profile profile =
  let accounted =
    profile.simplify +.
    profile.dependencies
  in

  KEvent.log
    L_info
    "@[<v>\
     SMC specialization profile:@,\
     total             : %.6fs@,\
     simplify_term     : %.6fs (%.1f%%)@,\
     dependencies      : %.6fs (%.1f%%)@,\
     other             : %.6fs (%.1f%%)@,\
     constraints       : %d@,\
     evaluations       : %d@,\
     learned           : %d@,\
     wake requests     : %d@,\
     enqueues          : %d@,\
     max queue size    : %d@]"
    profile.total

    profile.simplify
    (percentage
       profile.simplify
       profile.total)

    profile.dependencies
    (percentage
       profile.dependencies
       profile.total)

    (profile.total -. accounted)
    (percentage
       (profile.total -. accounted)
       profile.total)

    profile.constraints_created
    profile.evaluations
    profile.bindings_learned
    profile.wake_requests
    profile.enqueues
    profile.max_queue_size

let log_stats stats =
  let percent part total =
    if total = 0 then
      0.
    else
      100. *. float_of_int part /. float_of_int total
  in

  KEvent.log
    L_info
    "@[<v>\
     SMC simplifier statistics:@,\
     recursive calls     : %d@,\
     variables visited   : %d@,\
     applications visited: %d@,\
     substitutions       : %d (%.1f%% of variables)@,\
     constant folds      : %d@,\
     rewrites            : %d@,\
     ITE nodes           : %d@,\
     ITE pruned          : %d (%.1f%% of ITEs)@,\
     UF unfoldings       : %d@,\
     rebuilt terms       : %d@,\
     UF substitution time: %.6fs@]"
    stats.calls
    stats.vars
    stats.apps

    stats.substitutions
    (percent
       stats.substitutions
       stats.vars)

    stats.constant_folds
    stats.rewrites

    stats.ite_nodes
    stats.pruned_ites
    (percent
       stats.pruned_ites
       stats.ite_nodes)

    stats.uf_unfoldings
    stats.rebuilt_terms
    stats.uf_subst_time
