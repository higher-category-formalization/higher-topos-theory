module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.PointwiseSymmetricUnit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentMate
import HigherToposTheory.Chapter5.AdjunctionNaturalEquivalence

/-!
# The exponent-slot mate and the pointwise symmetric unit

HTT Proposition A.3.6.15 needs, at each object `a`, a unit for the
contravariant exponential `b ↦ x^b` at `a`. With `w = x^a` the candidate is
the transpose `e : a ⟶ x^w` of the swapped evaluation `a × x^a ⟶ x`, and the
composition maps `Map(b, w) ⟶ Map(a, x^b)`, `h ↦ x^h ∘ e`, must be
equivalences. Transposing along the chosen adjunction at `b` identifies this map
with `h ↦ ev_b ∘ (a × x^h) ∘ (a × e)`; dinaturality of the evaluation in the
exponent slot identifies that with `h ↦ ẽ ∘ (a × h)`, where `ẽ` is the swapped
evaluation itself, and this is an equivalence because `ẽ` is a counit for
multiplication by `a`.

The paired family supplies the adjunctions `· × b ⊣ (·)^b` only as a
homotopy-coherent family over the twisted-arrow parameter; its counits are not
strictly natural in the exponent. We isolate the dinaturality as the
proposition `ProductAdjointFamily.ExponentMate`: transposes of pointwise counits
of multiplication by `a` are pointwise units of the contravariant exponential.
Together with right adjoints for multiplication by each object, it gives the
pointwise units and hence HTT Proposition A.3.6.15. On poset nerves both inputs
hold outright.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.AdjointFunctorCategories LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {C : SSet.{u}} [C.Quasicategory]

local instance : C.op.Quasicategory := quasicategory_op

/-- Multiplication by the object `a` in the first slot, `b ↦ a × b`. -/
abbrev leftMultiplication (mul : C ⊗ C ⟶ C) (a : C _⦋0⦌) : C ⟶ C :=
  lift (SSet.const a) (𝟙 C) ≫ mul

omit [C.Quasicategory] in
set_option backward.isDefEq.respectTransparency false in
theorem leftMultiplication_app (mul : C ⊗ C ⟶ C) (a b : C _⦋0⦌) :
    (leftMultiplication mul a).app (op ⦋0⦌) b = mul.app (op ⦋0⦌) (a, b) := by
  simp only [leftMultiplication, NatTrans.comp_app, ConcreteCategory.comp_apply, lift_app_value]
  congr 1
  apply Prod.ext
  · change (SSet.const a : C ⟶ C).app (op ⦋0⦌) b = a
    rw [SSet.const_app]
    change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a = a
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by
      apply SimplexCategory.Hom.ext
      ext i
      fin_cases i
      rfl]
    simp
  · rfl

/-- **The exponent-slot mate.** Let `ẽ : a × w ⟶ x` be a pointwise counit for
multiplication by `a` (a pointwise unit of its opposite), and let
`e : a ⟶ x^w` be its transpose under the chosen unit at the exponent `w`. Then
`e` is a pointwise unit of the contravariant exponential `b ↦ x^b`. This is the
dinaturality of the evaluation in the exponent slot. -/
@[expose]
def ProductAdjointFamily.ExponentMate {mul : C ⊗ C ⟶ C} (F : ProductAdjointFamily mul)
    (x : C _⦋0⦌) : Prop :=
  ∀ (a : C _⦋0⦌) (y : C.op _⦋0⦌)
    (ev : C.op.Edge (opObjEquiv.symm x)
      ((opFunctor.map (leftMultiplication mul a)).app (op ⦋0⦌) y))
    (e : C.Edge a ((F.exponential x).app (op ⦋0⦌) y)),
    F.Transposes x (opObjEquiv y) a (opObjEquiv ev.edge) e.edge →
    IsPointwiseUnit (opFunctor.map (leftMultiplication mul a)) ev →
    IsPointwiseUnit (F.exponential x) e

/-- Every evaluation `z × y ⟶ x` has a transpose `z ⟶ x^y` under the chosen
unit at the exponent `y`. -/
theorem ProductAdjointFamily.exists_transposes {mul : C ⊗ C ⟶ C} (F : ProductAdjointFamily mul)
    (x y z : C _⦋0⦌) (ev : C.Edge (mul.app (op ⦋0⦌) (z, y)) x) :
    ∃ e : C.Edge z ((F.exponential x).app (op ⦋0⦌) (opObjEquiv.symm y)),
      F.Transposes x y z ev.edge e.edge := by
  let a : (Δ[0] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm y
  let l := atPoint C a ≫ mul
  let r := rightAt (F.paired ≫ rightEndpoint C C) a
  obtain ⟨η, hηh, hη⟩ := F.unitAt a
  let e₁ : C.Edge (l.app (op ⦋0⦌) z) x := ev.ofEq (fixedProduct_app_vertex mul y z).symm rfl
  obtain ⟨⟨k, hk⟩⟩ := Truncated.Quasicategory₂.fill21 (η.component z).toTruncated
    (e₁.map r).toTruncated
  let e' : C.Edge z (r.app (op ⦋0⦌) x) := Edge.ofTruncated k
  exact ⟨e'.ofEq rfl (F.exponential_app_vertex x y).symm, η, hηh, hη, e₁, e', rfl, rfl,
    ⟨Edge.CompStruct.ofTruncated hk⟩⟩

omit [C.Quasicategory] in
/-- The underlying edge `a × w ⟶ x` of an edge `x ⟶ a × w` of the opposite. -/
theorem exists_evaluation_of_opEdge (mul : C ⊗ C ⟶ C) (a x : C _⦋0⦌) (y : C.op _⦋0⦌)
    (ev : C.op.Edge (opObjEquiv.symm x)
      ((opFunctor.map (leftMultiplication mul a)).app (op ⦋0⦌) y)) :
    ∃ ev' : C.Edge (mul.app (op ⦋0⦌) (a, opObjEquiv y)) x, ev'.edge = opObjEquiv ev.edge := by
  refine ⟨Edge.mk (opObjEquiv ev.edge) ?_ ?_, rfl⟩
  · have h := congrArg (fun v ↦ opObjEquiv v) ev.tgt_eq
    simp only [SSet.op_δ, Equiv.apply_symm_apply, show (0 : Fin 2).rev = 1 from rfl] at h
    rw [h]
    exact leftMultiplication_app mul a (opObjEquiv y)
  · have h := congrArg (fun v ↦ opObjEquiv v) ev.src_eq
    simpa only [SSet.op_δ, Equiv.apply_symm_apply, show (1 : Fin 2).rev = 0 from rfl] using h

/-- Pointwise units of the contravariant exponential at every object, from the
exponent-slot mate and right adjoints for multiplication by each object. The
unit at `a` is the transpose of the counit of multiplication by `a` at `x`. -/
theorem ProductAdjointFamily.exists_isPointwiseUnit_of_exponentMate {mul : C ⊗ C ⟶ C}
    (F : ProductAdjointFamily mul) (x : C _⦋0⦌) (hF : F.ExponentMate x)
    (hR : ∀ a : C _⦋0⦌, ∃ g : C ⟶ C, IsQuasicategoryLeftAdjoint (leftMultiplication mul a) g)
    (a : C _⦋0⦌) :
    ∃ (y : C.op _⦋0⦌) (e : C.Edge a ((F.exponential x).app (op ⦋0⦌) y)),
      IsPointwiseUnit (F.exponential x) e := by
  obtain ⟨g, hg⟩ := hR a
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hg.op
  let y := (opFunctor.map g).app (op ⦋0⦌) (opObjEquiv.symm x)
  let ev : C.op.Edge (opObjEquiv.symm x)
      ((opFunctor.map (leftMultiplication mul a)).app (op ⦋0⦌) y) :=
    η.component (opObjEquiv.symm x)
  have hev : IsPointwiseUnit (opFunctor.map (leftMultiplication mul a)) ev :=
    η.isPointwiseUnit_component hη (opObjEquiv.symm x)
  obtain ⟨ev', hev'⟩ := exists_evaluation_of_opEdge mul a x y ev
  obtain ⟨e, he⟩ := F.exists_transposes x (opObjEquiv y) a ev'
  rw [hev'] at he
  exact ⟨y, e, hF a y ev e he hev⟩

/-- **HTT Proposition A.3.6.15, exponent-slot route.** Given the exponent-slot
mate and right adjoints for multiplication by each object, the contravariant
exponential `a ↦ x^a` sends the literal opposite of a colimit cocone to a limit
cone. -/
theorem ProductAdjointFamily.isLimitDiagram_oppositeCocone_of_exponentMate {mul : C ⊗ C ⟶ C}
    (F : ProductAdjointFamily mul) (x : C _⦋0⦌) (hF : F.ExponentMate x)
    (hR : ∀ a : C _⦋0⦌, ∃ g : C ⟶ C, IsQuasicategoryLeftAdjoint (leftMultiplication mul a) g)
    {K : SSet.{u}} (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (hq : IsColimitDiagram q) : IsLimitDiagram (oppositeCoconeDiagram q ≫ F.exponential x) :=
  isLimitDiagram_oppositeCocone_of_forall_exists_isPointwiseUnit (F.exponential x)
    (F.exists_isPointwiseUnit_of_exponentMate x hF hR) q hq

omit [C.Quasicategory] in
private theorem lift_whiskerRight_coherentIso {V W : SSet.{u}} (j : V ⟶ W)
    (t : coherentIso.{u} _⦋0⦌) :
    lift (𝟙 V) (SSet.const t) ≫ j ▷ coherentIso = j ≫ lift (𝟙 W) (SSet.const t) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

/-- The interchange of the Cartesian factors carries the chosen right adjoint
of multiplication by `a` in the second slot to a right adjoint of
multiplication by `a` in the first slot. -/
theorem ProductAdjointFamily.exists_rightAdjoint_leftMultiplication {mul : C ⊗ C ⟶ C}
    (F : ProductAdjointFamily mul) (c : CartesianProductInterchange mul) (a : C _⦋0⦌) :
    ∃ g : C ⟶ C, IsQuasicategoryLeftAdjoint (leftMultiplication mul a) g := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm a
  obtain ⟨η, _, hη⟩ := F.unitAt p
  have hadj := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η, hη⟩
  refine ⟨_, hadj.of_coherentIso_symm (lift (SSet.const a) (𝟙 C) ▷ coherentIso ≫ c.hom) ?_ ?_⟩
  · rw [reassoc_of% lift_whiskerRight_coherentIso, c.source]
  · rw [reassoc_of% lift_whiskerRight_coherentIso, c.target]
    have hp : stdSimplex.isTerminalObj₀.from C ≫ p = SSet.const a := by
      change stdSimplex.isTerminalObj₀.from C ≫ SSet.yonedaEquiv.symm a = _
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    change _ = lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C ≫ p) ≫ mul
    rw [hp, ← Category.assoc]
    congr 1

/-- **HTT Proposition A.3.6.15 from the exponent-slot mate.** With the
interchange of Cartesian factors, the exponent-slot mate alone makes the
contravariant exponential send the literal opposite of a colimit cocone to a
limit cone. -/
theorem ProductAdjointFamily.isLimitDiagram_oppositeCocone_of_exponentMate_of_interchange
    {mul : C ⊗ C ⟶ C} (F : ProductAdjointFamily mul) (c : CartesianProductInterchange mul)
    (x : C _⦋0⦌) (hF : F.ExponentMate x)
    {K : SSet.{u}} (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (hq : IsColimitDiagram q) : IsLimitDiagram (oppositeCoconeDiagram q ≫ F.exponential x) :=
  F.isLimitDiagram_oppositeCocone_of_exponentMate x hF
    (F.exists_rightAdjoint_leftMultiplication c) q hq

section Thin

local notation "RMap" => LeanFormalizations.Quasicategories.rightMappingSpace

omit [C.Quasicategory] in
set_option backward.isDefEq.respectTransparency false in
/-- Between right mapping spaces of quasicategories embedded in thin nerves, a
map is invertible in the Kan homotopy category exactly when an edge of the
target gives an edge of the source. -/
theorem isIso_toKanHomotopyCategory_map_iff_of_thin {W W' : SSet.{u}} [W.Quasicategory]
    [W'.Quasicategory] {P P' : Type u} [SmallCategory P] [SmallCategory P'] [Quiver.IsThin P]
    [Quiver.IsThin P'] (i : W ⟶ nerve P) (i' : W' ⟶ nerve P') [Mono i] [Mono i']
    {a b : W _⦋0⦌} {a' b' : W' _⦋0⦌} (f : RMap a b ⟶ RMap a' b') :
    IsIso (toKanHomotopyCategory.map f) ↔ (Nonempty (W'.Edge a' b') → Nonempty (W.Edge a b)) := by
  constructor
  · rintro hf ⟨e⟩
    obtain ⟨n, _, _⟩ := (@isIso_toKanHomotopyCategory_map_iff_of_kan _ _
      (LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (X := W) _ _)
      (LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (X := W') _ _)
      f).1 hf
    exact ⟨rightMappingSpaceVertexEquiv _ _ (n.app _ ((rightMappingSpaceVertexEquiv _ _).symm e))⟩
  · intro h
    have : ∀ k, IsIso (f.app k) := by
      rintro ⟨k⟩
      apply (isIso_iff_bijective _).2
      constructor
      · intro u v _
        exact (subsingleton_rightMappingSpace i _ _ (op k)).elim u v
      · intro v
        let v₀ := (RMap a' b').map (SimplexCategory.const ⦋0⦌ k 0).op v
        obtain ⟨e⟩ := h ⟨rightMappingSpaceVertexEquiv _ _ v₀⟩
        let u₀ := (rightMappingSpaceVertexEquiv a b).symm e
        let u := (RMap a b).map (SimplexCategory.const k ⦋0⦌ 0).op u₀
        exact ⟨u, (subsingleton_rightMappingSpace i' _ _ (op k)).elim _ _⟩
    have : IsIso f := NatIso.isIso_of_isIso_app _
    exact inferInstanceAs (IsIso (toKanHomotopyCategory.map f))

omit [C.Quasicategory] in
/-- Edges of the opposite are the reversed edges. -/
theorem nonempty_opEdge_iff {a b : C _⦋0⦌} :
    Nonempty (C.op.Edge (opObjEquiv.symm b) (opObjEquiv.symm a)) ↔ Nonempty (C.Edge a b) :=
  edgeOpp.symm

/-- In quasicategories embedded in thin nerves, an edge `e : a ⟶ g y` is a
pointwise unit exactly when every edge `a ⟶ g z` gives an edge `y ⟶ z`. -/
theorem isPointwiseUnit_iff_of_thin {D : SSet.{u}} [D.Quasicategory] {P Q : Type u}
    [SmallCategory P] [SmallCategory Q] [Quiver.IsThin P] [Quiver.IsThin Q]
    (i : C.op ⟶ nerve P) (j : D.op ⟶ nerve Q) [Mono i] [Mono j]
    (g : D ⟶ C) {a : C _⦋0⦌} {y : D _⦋0⦌} (e : C.Edge a (g.app (op ⦋0⦌) y)) :
    IsPointwiseUnit g e ↔
      ∀ z : D _⦋0⦌, Nonempty (C.Edge a (g.app (op ⦋0⦌) z)) → Nonempty (D.Edge y z) := by
  let : D.op.Quasicategory := quasicategory_op
  refine forall_congr' fun z ↦ ?_
  rw [isIso_toKanHomotopyCategory_map_iff_of_thin j i, ← edgeOpp, ← edgeOpp]

/-- On a poset nerve the exponent-slot mate holds for every paired family. -/
theorem ProductAdjointFamily.exponentMate_poset {A : Type u} [PartialOrder A]
    {mul : nerve A ⊗ nerve A ⟶ nerve A} (F : ProductAdjointFamily mul) (x : (nerve A) _⦋0⦌) :
    F.ExponentMate x := by
  intro a y ev e _ hev
  let i := (nerveOpIso A).inv
  let j := opFunctorCompOpFunctorIso.hom.app (nerve A)
  rw [isPointwiseUnit_iff_of_thin i j]
  rw [isPointwiseUnit_iff_of_thin j j] at hev
  intro z hz
  apply hev z
  obtain ⟨b, rfl⟩ := opObjEquiv.symm.surjective z
  have h := edgeOpp.1 ((F.nonemptyEdge_iff x b a).2 hz)
  rwa [← leftMultiplication_app] at h

/-- On a poset nerve with symmetric multiplication on objects, multiplication
by each object in the first slot has the chosen exponential as right adjoint. -/
theorem ProductAdjointFamily.exists_rightAdjoint_leftMultiplication_poset {A : Type u}
    [PartialOrder A] {mul : nerve A ⊗ nerve A ⟶ nerve A} (F : ProductAdjointFamily mul)
    (symmetry : ∀ y z : (nerve A) _⦋0⦌, mul.app (op ⦋0⦌) (y, z) = mul.app (op ⦋0⦌) (z, y))
    (a : (nerve A) _⦋0⦌) :
    ∃ g : nerve A ⟶ nerve A, IsQuasicategoryLeftAdjoint (leftMultiplication mul a) g := by
  let p : (Δ[0] : SSet.{u}) ⟶ nerve A := SSet.yonedaEquiv.symm a
  obtain ⟨η, _, hη⟩ := F.unitAt p
  have hm : leftMultiplication mul a = atPoint (nerve A) p ≫ mul := by
    apply hom_ext_thinNerve
    intro z
    rw [leftMultiplication_app, fixedProduct_app_vertex, symmetry]
  refine ⟨rightAt (F.paired ≫ rightEndpoint (nerve A) (nerve A)) p, ?_⟩
  rw [hm]
  exact (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η, hη⟩

end Thin

end

end HigherToposTheory.WeakExponentialLimit
