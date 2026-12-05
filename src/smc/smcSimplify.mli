(* Conservative partial evaluator for SMC traces.

   Unlike Simplify, this module does not perform algebraic normalization.
   Its purpose is only to exploit concrete values from a sampled trace.

   In particular:
   - variables absent from the model are left untouched;
   - symbolic arithmetic is not rearranged;
   - boolean operators are not expanded;
   - defined UFs are unfolded;
   - ITE branches are evaluated lazily whenever the condition is concrete.
*)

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

val simplify :
  TransSys.pred_def list ->
  Model.t ->
  Term.t ->
  Term.t

val simplify_with_stats :
  TransSys.pred_def list ->
  Model.t ->
  Term.t ->
  Term.t * stats

val classify : Term.t -> truth

(** Prepare model-independent UF bodies for reuse across sampled traces. *)
val prepare_uf_defs : TransSys.pred_def list -> TransSys.pred_def list

val specialize :
  TransSys.pred_def list ->
  Model.t ->
  Term.t list ->
  fixpoint_result

val residual_term :
  Term.t list ->
  Term.t

val log_profile : profile -> unit
val log_stats : stats -> unit
