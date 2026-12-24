module

import HigherToposTheory.Chapter5.EquationalTheoryIndCategories
import Mathlib.Data.Fintype.EquivFin

/-!
# Quivers as an equational theory with two sorts

A quiver has a sort of vertices, a sort of edges, and two operations from edges to vertices, the
source and the target. There are no equations. A model is the same as two sets `V`, `E` with two
maps `E → V` (`ofMaps`, `iso_ofMaps`).

A finitely presented quiver has finitely many vertices and edges (`finite_of_isFinitelyPresented`),
because there are only finitely many terms in finitely many variables. The quiver `loop` with one
vertex and one edge is finitely presented: it has one generator, an edge, and one relation, source
equals target. The quiver `ray` with vertices `0, 1, 2, …` and an edge from `n` to `n + 1` is not
finitely presented, so it is not a finitely presentable object, and the corresponding Ind-object is
not representable. By HTT Example 5.3.0.1 it is still a filtered colimit of finite quivers.
-/

open CategoryTheory HigherToposTheory AlgebraicSignature EquationalTheory

namespace QuiverEquationalTheory

/-- Vertices and edges. -/
inductive Sorts : Type
  | vertex
  | edge
  deriving DecidableEq

/-- Source and target. -/
inductive Operation : List Sorts → Sorts → Type
  | src : Operation [.edge] .vertex
  | tgt : Operation [.edge] .vertex

/-- The signature of quivers. -/
abbrev signature : AlgebraicSignature.{0} := ⟨Sorts, Operation⟩

/-- The equational theory of quivers. -/
abbrev theory : EquationalTheory.{0} := ⟨signature, fun _ ↦ ∅⟩

/-- The arguments of an operation with a single argument, an edge. -/
def single {M : Sorts → Type} (e : M .edge) :
    ∀ i : Fin [Sorts.edge].length, M ([Sorts.edge].get i) :=
  Fin.cons e finZeroElim

theorem single_eq {M : Sorts → Type}
    (x : ∀ i : Fin [Sorts.edge].length, M ([Sorts.edge].get i)) :
    single (x (0 : Fin 1)) = x :=
  funext fun i : Fin 1 ↦ by fin_cases i; rfl

/-- The quiver with vertices `V`, edges `E`, and the given source and target maps. -/
def ofMaps {V E : Type} (s t : E → V) : theory.Model where
  carrier
    | .vertex => V
    | .edge => E
  str := ⟨fun {_ _} o ↦ match o with
    | .src => fun x ↦ s (x (0 : Fin 1))
    | .tgt => fun x ↦ t (x (0 : Fin 1))⟩
  holds he := he.elim

section

variable (M : theory.Model)

instance : signature.Structure M.carrier := M.str

/-- The source of an edge. -/
def src (e : M .edge) : M .vertex :=
  Structure.op (S := signature) (M := M.carrier) Operation.src (single e)

/-- The target of an edge. -/
def tgt (e : M .edge) : M .vertex :=
  Structure.op (S := signature) (M := M.carrier) Operation.tgt (single e)

variable {M}

/-- A morphism of quivers is a map of vertices and a map of edges, compatible with source and
target. -/
def homMk {N : theory.Model} (f : M .vertex → N .vertex) (g : M .edge → N .edge)
    (hs : ∀ e, f (src M e) = src N (g e)) (ht : ∀ e, f (tgt M e) = tgt N (g e)) : M ⟶ N where
  app
    | .vertex => f
    | .edge => g
  app_op := by
    intro l s o x
    change Operation l s at o
    cases o with
    | src =>
      rw [← single_eq (M := M.carrier) x]
      exact (hs _).trans (congrArg (Structure.op (S := signature) (M := N.carrier) Operation.src)
        (funext fun i : Fin 1 ↦ by fin_cases i; rfl))
    | tgt =>
      rw [← single_eq (M := M.carrier) x]
      exact (ht _).trans (congrArg (Structure.op (S := signature) (M := N.carrier) Operation.tgt)
        (funext fun i : Fin 1 ↦ by fin_cases i; rfl))

/-- Every model of the theory is given by a source and a target map. -/
theorem iso_ofMaps (M : theory.Model) : Nonempty (ofMaps (src M) (tgt M) ≅ M) := by
  let f : ofMaps (src M) (tgt M) ⟶ M :=
    homMk (M := ofMaps (src M) (tgt M)) (N := M) id id (fun _ ↦ rfl) fun _ ↦ rfl
  have : IsIso f := Model.isIso_of_bijective f fun s ↦ by
    cases (s : Sorts) <;> exact Function.bijective_id
  exact ⟨asIso f⟩

end

/-! ### Finitely presented quivers are finite -/

/-- The source of an edge term. -/
def srcTm {X : Sorts → Type} (t : signature.Term X Sorts.edge) : signature.Term X Sorts.vertex :=
  .app (S := signature) Operation.src (single (M := signature.Term X) t)

/-- The target of an edge term. -/
def tgtTm {X : Sorts → Type} (t : signature.Term X Sorts.edge) : signature.Term X Sorts.vertex :=
  .app (S := signature) Operation.tgt (single (M := signature.Term X) t)

theorem realize_srcTm {X : Sorts → Type} {M : theory.Model} (v : ∀ s, X s → M s)
    (t : signature.Term X Sorts.edge) : (srcTm t).realize v = src M (t.realize v) :=
  congrArg (Structure.op (S := signature) (M := M.carrier) Operation.src)
    (funext fun i : Fin 1 ↦ by fin_cases i; rfl)

theorem realize_tgtTm {X : Sorts → Type} {M : theory.Model} (v : ∀ s, X s → M s)
    (t : signature.Term X Sorts.edge) : (tgtTm t).realize v = tgt M (t.realize v) :=
  congrArg (Structure.op (S := signature) (M := M.carrier) Operation.tgt)
    (funext fun i : Fin 1 ↦ by fin_cases i; rfl)

/-- Edge terms are variables, and vertex terms are variables, sources or targets of edge
variables. -/
theorem term_cases {X : Sorts → Type} : ∀ {s : Sorts} (t : signature.Term X s),
    match s, t with
    | .edge, t => ∃ x : X .edge, t = .var x
    | .vertex, t => (∃ x : X .vertex, t = .var x) ∨ (∃ x : X .edge, t = srcTm (.var x)) ∨
        ∃ x : X .edge, t = tgtTm (.var x)
  | .edge, .var x => ⟨x, rfl⟩
  | .vertex, .var x => .inl ⟨x, rfl⟩
  | _, .app Operation.src a => by
      obtain ⟨x, hx⟩ := term_cases (a (0 : Fin 1))
      refine .inr (.inl ⟨x, ?_⟩)
      rw [← single_eq (M := signature.Term X) a, hx]
      rfl
  | _, .app Operation.tgt a => by
      obtain ⟨x, hx⟩ := term_cases (a (0 : Fin 1))
      refine .inr (.inr ⟨x, ?_⟩)
      rw [← single_eq (M := signature.Term X) a, hx]
      rfl

/-- There are only finitely many terms in finitely many variables. -/
theorem finite_term {X : Sorts → Type} [Finite ((s : Sorts) × X s)] (s : Sorts) :
    Finite (signature.Term X s) := by
  have (s : Sorts) : Finite (X s) :=
    Finite.of_injective (fun x ↦ (⟨s, x⟩ : (s : Sorts) × X s)) sigma_mk_injective
  cases s with
  | edge =>
    exact Finite.of_surjective (fun x : X .edge ↦ Term.var (S := signature) x) fun t ↦ by
      obtain ⟨x, rfl⟩ := term_cases t
      exact ⟨x, rfl⟩
  | vertex =>
    let f : X .vertex ⊕ X .edge ⊕ X .edge → signature.Term X Sorts.vertex :=
      Sum.elim (fun x ↦ .var x) (Sum.elim (fun x ↦ srcTm (.var x)) fun x ↦ tgtTm (.var x))
    refine Finite.of_surjective f fun t ↦ ?_
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ := term_cases t
    · exact ⟨.inl x, rfl⟩
    · exact ⟨.inr (.inl x), rfl⟩
    · exact ⟨.inr (.inr x), rfl⟩

/-- A quiver given by finitely many generators and relations has finitely many vertices and
edges. -/
theorem finite_of_isFinitelyPresented {M : theory.Model} (h : IsFinitelyPresented M) (s : Sorts) :
    Finite (M s) := by
  obtain ⟨X, hX, R, _, ⟨e⟩⟩ := h
  have : Finite ((s : Sorts) × X s) := hX
  have := finite_term (X := X) s
  refine Finite.of_surjective
    (fun t : signature.Term X s ↦ e.hom.app s (t.realize (generator R))) fun m ↦ ?_
  obtain ⟨t, ht⟩ := exists_realize_generator R (e.inv.app s m)
  exact ⟨t, (congrArg _ ht).trans (congrArg (fun g : M ⟶ M ↦ g.app s m) e.inv_hom_id)⟩

/-! ### The loop -/

/-- The quiver with one vertex and one edge. -/
def loop : theory.Model := ofMaps (V := Unit) (E := Unit) id id

/-- One generator, an edge. -/
inductive OneEdge : Sorts → Type
  | e : OneEdge .edge

/-- The relation that the source of the generator is its target. -/
def loopRelation : signature.Equation OneEdge :=
  ⟨Sorts.vertex, srcTm (.var .e), tgtTm (.var .e)⟩

/-- The loop is generated by one edge `e`, with the relation that the source of `e` is its
target. -/
theorem nonempty_presented_iso_loop :
    Nonempty (presented (T := theory) {loopRelation} ≅ loop) := by
  let P : theory.Model := presented {loopRelation}
  let e : P .edge := generator (T := theory) {loopRelation} Sorts.edge OneEdge.e
  have he : src P e = tgt P e := by
    have h := holds_generator (T := theory) {loopRelation} (Set.mem_singleton loopRelation)
    exact (realize_srcTm (M := P) _ _).symm.trans (h.trans (realize_tgtTm (M := P) _ _))
  let v : ∀ s, OneEdge s → loop s := fun | _, .e => ()
  let f : P ⟶ loop := presentedDesc v (by
    rintro _ rfl
    exact (realize_srcTm (M := loop) v _).trans (realize_tgtTm (M := loop) v _).symm)
  let g : loop ⟶ P := homMk (fun _ ↦ src P e) (fun _ ↦ e) (fun _ ↦ rfl) fun _ ↦ he
  refine ⟨⟨f, g, presented_hom_ext ?_, Model.hom_ext ?_⟩⟩
  · rintro _ ⟨⟩
    rfl
  · rintro (_ | _) _ <;> rfl

/-- The loop is finitely presented, and so is a finitely presentable object. -/
theorem isFinitelyPresented_loop : IsFinitelyPresented loop := by
  obtain ⟨e⟩ := nonempty_presented_iso_loop
  have : Finite ((s : Sorts) × OneEdge s) := Finite.of_injective (fun _ ↦ ()) fun
    | ⟨_, .e⟩, ⟨_, .e⟩, _ => rfl
  exact ⟨OneEdge, this, _, Set.finite_singleton _, ⟨e⟩⟩

/-! ### The infinite ray -/

/-- The quiver with vertices the natural numbers and an edge from `n` to `n + 1` for every `n`. -/
def ray : theory.Model := ofMaps (V := ℕ) (E := ℕ) id Nat.succ

theorem not_isFinitelyPresented_ray : ¬ IsFinitelyPresented ray := fun h ↦
  not_finite_iff_infinite.2 (inferInstanceAs (Infinite ℕ)) (finite_of_isFinitelyPresented h .edge)

theorem not_isFinitelyPresentable_ray : ¬ IsFinitelyPresentable.{0} ray := fun h ↦
  not_isFinitelyPresented_ray ((isFinitelyPresentable_iff ray).1 h)

/-- The Ind-object of the ray is not in the image of the Yoneda embedding. -/
theorem not_mem_essImage_yoneda_ray :
    ¬ (Ind.yoneda (C := FinitelyPresentedModels theory)).essImage
      ((modelsEquivIndFinitelyPresented theory).functor.obj ray) := by
  rintro ⟨M, ⟨e⟩⟩
  let e' : M.obj ≅ ray := (modelsEquivIndFinitelyPresented theory).functor.preimageIso
    ((finitelyPresentedModelsInclusionCompEquivInd theory).app M ≪≫ e)
  exact not_isFinitelyPresented_ray (M.property.of_iso e')

end QuiverEquationalTheory
