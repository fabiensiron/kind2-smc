open OUnit2

module S = SmcSimplify

let assert_term = assert_equal ~cmp:Term.equal ~printer:Term.string_of_term
let num = Term.mk_num_of_int
let fresh = Var.mk_fresh_var

let test_uf_samples _ =
  let guard = fresh Type.t_bool and input = fresh Type.t_int in
  let a = fresh Type.t_int and b = fresh Type.t_int in
  let v = Term.mk_var in
  (* The inner binding shadows a; its RHS refers to the outer a. *)
  let body = Term.mk_let [a, v input]
      (Term.mk_let [a, Term.mk_plus [v a; num 1]; b, v a]
         (Term.mk_ite (v guard)
            (Term.mk_ite (Term.mk_lt [v b; num 0]) (v b) (v a))
            (num 9))) in
  let uf = UfSymbol.mk_uf_symbol "smc_test_choose"
      [Type.t_bool; Type.t_int] Type.t_int in
  let defs = S.prepare_uf_defs [uf, ([guard; input], body)] in
  let expected_body = Term.mk_ite (v guard)
      (Term.mk_ite (Term.mk_lt [v input; num 0])
         (v input) (Term.mk_plus [v input; num 1]))
      (num 9) in
  (match defs with
   | [_, (_, prepared)] -> assert_term expected_body prepared
   | _ -> assert_failure "missing UF definition");
  let g = fresh Type.t_bool and x = fresh Type.t_int in
  let app = Term.mk_uf uf [v g; v x] in
  let simplify bindings = S.simplify defs (Model.of_list bindings) app in
  let sample flag n = [g, Model.Term (Term.mk_bool flag); x, Model.Term (num n)] in
  assert_term (num 5) (simplify (sample true 4));
  assert_term (num 9) (simplify (sample false 4));
  assert_term (num (-2)) (simplify (sample true (-2)));
  assert_term (Term.mk_ite (v g) (num 5) (num 9))
    (simplify [x, Model.Term (num 4)])

let test_unchanged_bodies _ =
  let x = fresh Type.t_int in
  let uf = UfSymbol.mk_uf_symbol "smc_test_large" [Type.t_int] Type.t_bool in
  let check body =
    match S.prepare_uf_defs [uf, ([x], body)] with
    | [_, (_, prepared)] -> assert_term body prepared
    | _ -> assert_failure "missing UF definition"
  in
  let rec double depth value =
    if depth = 0 then Term.mk_eq [value; num 0]
    else
      let a = fresh Type.t_int in
      Term.mk_let [a, value]
        (double (depth - 1) (Term.mk_plus [Term.mk_var a; Term.mk_var a]))
  in
  check (double 15 (Term.mk_var x));
  let y = fresh Type.t_int in
  check (Term.mk_let [y, num 1]
           (Term.mk_forall [x] (Term.mk_eq [Term.mk_var x; Term.mk_var y])));
  check (snd (Term.mk_named (double 1 (Term.mk_var x))))

let test_partial_arithmetic _ =
  let simplify = S.simplify [] (Model.create 1) in
  let quotient = Term.mk_intdiv [num 1; num 0] in
  let undecided = Term.mk_eq [quotient; num 0] in
  assert_term quotient (simplify quotient);
  assert_term Term.t_false (simplify (Term.mk_and [Term.t_false; undecided]));
  assert_term Term.t_true (simplify (Term.mk_or [Term.t_true; undecided]))

let test_wakeup_and_conflict _ =
  let a = fresh Type.t_int and b = fresh Type.t_int in
  let bind v n = Term.mk_eq [Term.mk_var v; num n] in
  let relation = Term.mk_eq [Term.mk_var a; Term.mk_plus [Term.mk_var b; num 1]] in
  let specialize constraints = S.specialize [] (Model.create 2) constraints in
  (match specialize [relation; bind b 4] with
   | S.Fixed_point {model; residual = []; _} ->
     assert_term (num 5) (S.simplify [] model (Term.mk_var a))
   | _ -> assert_failure "late binding did not propagate");
  match specialize [relation; bind a 3; bind b 4] with
  | S.Infeasible -> ()
  | _ -> assert_failure "conflicting trace accepted"

let () = run_test_tt_main ("SMC specialization" >::: [
  "prepared UF across samples" >:: test_uf_samples;
  "compact and binder-sensitive bodies" >:: test_unchanged_bodies;
  "unknown arithmetic and short circuits" >:: test_partial_arithmetic;
  "wakeup and conflict" >:: test_wakeup_and_conflict;
])
