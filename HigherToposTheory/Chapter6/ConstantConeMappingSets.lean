module

public import HigherToposTheory.Chapter6.SphereHomotopyGroups
public import HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
public import HigherToposTheory.Chapter2.UndercategoryFiberLimits
import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter6.ArrowSquares
import all HigherToposTheory.Chapter2.UndercategoryFiberLimits
import all HigherToposTheory.Chapter6.SphereHomotopyGroups
import all HigherToposTheory.Chapter7.LeftAdjointableSquares
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Maps to the sphere cotensor as homotopy groups of spaces of morphisms

Let `C` be a quasicategory, `x` an object and `q` a limit cone on the constant diagram at `x` of
shape `Sⁿ = ∂Δ[n + 1]`. Evaluation at the base point is an object `x ^ Sⁿ ⟶ x` of the slice over `x`
(HTT Definition 6.5.1.1). We describe the maps to it in the homotopy category of the slice.

- `sliceObjectMaps d`, for an object `d : y ⟶ x` of the slice, is the space of morphisms from `y` to
  `x`, and `sliceObjectPoint d` is its point `d`.
- `sphereEvaluationHom d` is a map from the simplicial homotopy group `πₙ(Map(y, x), d)` to the
  homotopy classes of maps from `d` to `x ^ Sⁿ ⟶ x` in the slice.
  `sphereEvaluationHom_sphereClass` characterizes it.
- `bijective_sphereEvaluationHom`: it is bijective for `n > 0`.
- `exists_homMk_comp_sphereEvaluationHom`: it is natural in `d`. The induced map of homotopy groups
  comes from a pointed map of spaces of morphisms, so it is a homomorphism.
- `sphereEvaluationHom_one`: for `d = id_x` the neutral element goes to the constant map
  `x ⟶ x ^ Sⁿ`.

A map `Sⁿ ⟶ Map(y, x)` is a cone on the constant diagram at `x` with cone point `y`. The limit cone
`q` is final among all cones, which gives a morphism from `y` to `x ^ Sⁿ`. The slices over constant
diagrams are right fibrations over `C`, and restriction to the base point of the sphere makes the
morphism compatible with `d`.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom
  boundaryLastVertex rightFibrations rightAnodyneExtensions_terminalEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Right fibrations with a final object -/

section RightFibration

variable {R D : SSet.{u}} [R.Quasicategory] {r : R ⟶ D} {Q : R _⦋0⦌}

private theorem exists_edge_of_isFinal (hQ : IsFinal R Q) (v : R _⦋0⦌) : Nonempty (Edge v Q) := by
  obtain ⟨t⟩ := nonempty_isTerminal_of_isFinal hQ
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom (t.from (HomotopyCategory.mk v))
  exact ⟨e⟩

private theorem homMk_eq_of_isFinal (hQ : IsFinal R Q) {v : R _⦋0⦌} (e e' : Edge v Q) :
    homMk e = homMk e' := by
  obtain ⟨t⟩ := nonempty_isTerminal_of_isFinal hQ
  exact t.hom_ext _ _

omit [R.Quasicategory] in
private theorem homMk_map_ofEq_congr {v v' : R _⦋0⦌} {e e' : Edge v v'} (h : homMk e = homMk e')
    {d d' : D _⦋0⦌} (hv : r.app (op ⦋0⦌) v = d) (hv' : r.app (op ⦋0⦌) v' = d') :
    homMk ((e.map r).ofEq hv hv') = homMk ((e'.map r).ofEq hv hv') := by
  subst hv hv'
  exact congrArg (mapHomotopyCategory r).map h

omit [R.Quasicategory] in
/-- A right fibration lifts edges with prescribed target. -/
private theorem exists_edge_over (hr : IsRightFibration r) (v' : R _⦋0⦌) {d : D _⦋0⦌}
    (e : Edge d (r.app (op ⦋0⦌) v')) : ∃ (v : R _⦋0⦌) (h : Edge v v'),
      r.app (op ⦋0⦌) v = d ∧ r.app (op ⦋1⦌) h.edge = e.edge := by
  have hr' : rightFibrations r := (isRightFibration_iff_rightFibrations r).1 hr
  have := rightAnodyneExtensions_terminalEndpoint _ hr'
  have sq : CommSq (SSet.yonedaEquiv.symm v') (stdSimplex.δ (0 : Fin 2)) r
      (SSet.yonedaEquiv.symm e.edge) := ⟨by
    rw [e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]⟩
  let l := sq.lift
  have h₀ : R.δ 0 (SSet.yonedaEquiv l) = v' := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, sq.fac_left, Equiv.apply_symm_apply]
  have h₁ : r.app (op ⦋1⦌) (SSet.yonedaEquiv l) = e.edge := by
    rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  refine ⟨R.δ 1 (SSet.yonedaEquiv l), Edge.mk (SSet.yonedaEquiv l) rfl h₀, ?_, h₁⟩
  exact (ConcreteCategory.congr_hom (r.naturality (SimplexCategory.δ (1 : Fin 2)).op)
    (SSet.yonedaEquiv l)).trans ((congrArg (D.δ 1) h₁).trans e.src_eq)

omit [R.Quasicategory] in
/-- Two edges with the same target over a triangle. -/
private theorem exists_edge_over_of_triangle (hr : IsRightFibration r) {v v' w : R _⦋0⦌}
    (e : Edge v w) (e' : Edge v' w) (t : D _⦋2⦌) (h₀ : D.δ 0 t = r.app (op ⦋1⦌) e'.edge)
    (h₁ : D.δ 1 t = r.app (op ⦋1⦌) e.edge) {s : D _⦋1⦌} (h₂ : D.δ 2 t = s) :
    ∃ h : Edge v v', r.app (op ⦋1⦌) h.edge = s := by
  have := hr 1 2 (by decide)
  have w : SSet.yonedaEquiv.symm e.edge ≫ 𝟙 _ = SSet.yonedaEquiv.symm e.edge := Category.comp_id _
  let top := horn₂₂.isPushout.{u}.desc (SSet.yonedaEquiv.symm e.edge)
    (SSet.yonedaEquiv.symm e'.edge) (e.δ_zero_yonedaEquiv_symm.trans
      e'.δ_zero_yonedaEquiv_symm.symm)
  have sq : CommSq top (horn 2 2).ι r (SSet.yonedaEquiv.symm t) := ⟨by
    apply horn₂₂.isPushout.hom_ext
    · rw [IsPushout.inl_desc_assoc, ← Category.assoc, horn.ι_ι, SSet.yonedaEquiv_symm_comp,
        stdSimplex.δ_comp_yonedaEquiv_symm, h₁]
    · rw [IsPushout.inr_desc_assoc, ← Category.assoc, horn.ι_ι, SSet.yonedaEquiv_symm_comp,
        stdSimplex.δ_comp_yonedaEquiv_symm, h₀]⟩
  let l := SSet.yonedaEquiv sq.lift
  have hl₀ : R.δ 0 l = e'.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      ← horn.ι_ι 2 0 (by decide), Category.assoc, sq.fac_left]
    exact horn₂₂.isPushout.inr_desc _ _ _
  have hl₁ : R.δ 1 l = e.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      ← horn.ι_ι 2 1 (by decide), Category.assoc, sq.fac_left]
    exact horn₂₂.isPushout.inl_desc _ _ _
  have hl : r.app (op ⦋2⦌) l = t := by
    rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  refine ⟨Edge.mk (R.δ 2 l) ?_ ?_, ?_⟩
  · rw [← e.src_eq, ← hl₁]
    exact (SSet.δ_comp_δ_apply (S := R) (i := 1) (j := 1) le_rfl l)
  · rw [← e'.src_eq, ← hl₀]
    exact (SSet.δ_comp_δ_apply (S := R) (i := 0) (j := 1) (by decide) l)
  · rw [← h₂, ← hl]
    exact ConcreteCategory.congr_hom (r.naturality (SimplexCategory.δ (2 : Fin 3)).op) l

/-- The morphism `d ⟶ r Q` which comes from the morphism of a point `v` over `d` to the final
object `Q`. -/
private def finalClass (hQ : IsFinal R Q) {v : R _⦋0⦌} {d : D _⦋0⦌} (hv : r.app (op ⦋0⦌) v = d) :
    HomotopyCategory.mk d ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) Q) :=
  homMk (((exists_edge_of_isFinal hQ v).some.map r).ofEq hv rfl)

private theorem finalClass_eq (hQ : IsFinal R Q) {v : R _⦋0⦌} {d : D _⦋0⦌}
    (hv : r.app (op ⦋0⦌) v = d) (e : Edge v Q) :
    finalClass hQ hv = homMk ((e.map r).ofEq hv rfl) :=
  homMk_map_ofEq_congr (homMk_eq_of_isFinal hQ _ _) _ _

private theorem homMk_comp_finalClass (hQ : IsFinal R Q) {v v' : R _⦋0⦌} {d d' : D _⦋0⦌}
    (hv : r.app (op ⦋0⦌) v = d) (hv' : r.app (op ⦋0⦌) v' = d') (h : Edge v' v)
    (f : Edge d' d) (hf : r.app (op ⦋1⦌) h.edge = f.edge) :
    homMk f ≫ finalClass hQ hv = finalClass hQ hv' := by
  subst hv hv'
  obtain ⟨t⟩ := nonempty_isTerminal_of_isFinal hQ
  obtain ⟨e⟩ := exists_edge_of_isFinal hQ v
  obtain ⟨e'⟩ := exists_edge_of_isFinal hQ v'
  rw [finalClass_eq hQ rfl e, finalClass_eq hQ rfl e']
  obtain rfl : h.map r = f := Edge.ext hf
  exact ((mapHomotopyCategory r).map_comp _ _).symm.trans
    (congrArg (mapHomotopyCategory r).map (t.hom_ext (homMk h ≫ homMk e) (homMk e')))

private theorem exists_finalClass_eq [D.Quasicategory] (hr : IsRightFibration r)
    (hQ : IsFinal R Q) {d : D _⦋0⦌}
    (m : HomotopyCategory.mk d ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) Q)) :
    ∃ (v : R _⦋0⦌) (hv : r.app (op ⦋0⦌) v = d), finalClass hQ hv = m := by
  obtain ⟨e, rfl⟩ := SliceClassification.exists_homMk_eq m
  obtain ⟨v, h, hv, he⟩ := exists_edge_over hr Q e
  refine ⟨v, hv, (finalClass_eq hQ hv h).trans (congrArg homMk (Edge.ext he))⟩

private theorem exists_edge_of_finalClass_eq [D.Quasicategory] (hr : IsRightFibration r)
    (hQ : IsFinal R Q)
    {v v' : R _⦋0⦌} {d : D _⦋0⦌} (hv : r.app (op ⦋0⦌) v = d) (hv' : r.app (op ⦋0⦌) v' = d)
    (h : finalClass hQ hv = finalClass hQ hv') :
    ∃ e : Edge v v', r.app (op ⦋1⦌) e.edge = (Edge.id d).edge := by
  obtain ⟨e⟩ := exists_edge_of_isFinal hQ v
  obtain ⟨e'⟩ := exists_edge_of_isFinal hQ v'
  rw [finalClass_eq hQ hv e, finalClass_eq hQ hv' e'] at h
  obtain ⟨t⟩ := exists_compStruct_of_homMk_comp_eq (u := Edge.id d) (v := (e'.map r).ofEq hv' rfl)
    (w := (e.map r).ofEq hv rfl) (by rw [HomotopyCategory.homMk_id, Category.id_comp, h])
  exact exists_edge_over_of_triangle hr e e' t.simplex t.d₀ t.d₁ t.d₂

end RightFibration

/-! ### Mapping spaces as fibres of undercategories -/

section Fibre

variable {C S S' T T' : SSet.{u}} {x : C _⦋0⦌}

variable (x) in
/-- Let `a : T ⟶ C` be a diagram. This is the space of cocones under `a` with cone point `x`, the
strict fibre of `C_{a/} ⟶ C` over `x`. For `T = Δ[0]` it is the space of morphisms from an object to
`x`. -/
abbrev coconesTo (a : T ⟶ C) : SSet.{u} :=
  simplicialUndercategoryFiber a (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)

variable (x) in
/-- The slice of `C` over the constant diagram of shape `S` at `x`. -/
private abbrev constSlice (S : SSet.{u}) : SSet.{u} :=
  simplicialOvercategory (SSet.const x : S ⟶ C)

variable (S) in
/-- A map from `S` to the space of cocones under `a` is a lift of `a` to the slice over the constant
diagram of shape `S`. -/
private def coconesHomEquiv (a : T ⟶ C) : (S ⟶ coconesTo x a) ≃
    { g : T ⟶ constSlice x S // g ≫ simplicialOvercategoryProjection _ = a } :=
  (simplicialUndercategoryFiberHomEquiv a _ S).trans
    { toFun f :=
        ⟨(simplicialOvercategoryHomEquiv _ T).symm ⟨f.1, f.2.2.trans (SSet.comp_const _ _)⟩,
        by rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]; exact f.2.1⟩
      invFun g := ⟨(simplicialOvercategoryHomEquiv _ T g.1).1,
        (simplicialOvercategoryProjection_homEquiv _ g.1).symm.trans g.2,
        (simplicialOvercategoryHomEquiv _ T g.1).2.trans (SSet.comp_const _ _).symm⟩
      left_inv f := Subtype.ext (by simp)
      right_inv g := Subtype.ext (by simp) }

private theorem homEquiv_coconesHomEquiv (a : T ⟶ C) (g : S ⟶ coconesTo x a) :
    (simplicialOvercategoryHomEquiv _ T (coconesHomEquiv S a g).1).1 =
      (simplicialUndercategoryFiberHomEquiv a _ S g).1 := by
  change (simplicialOvercategoryHomEquiv _ T
    ((simplicialOvercategoryHomEquiv _ T).symm ⟨_, _⟩)).1 = _
  rw [Equiv.apply_symm_apply]

private theorem coconesHomEquiv_precomp (a : T ⟶ C) (u : S' ⟶ S) (g : S ⟶ coconesTo x a) :
    (coconesHomEquiv S' a (u ≫ g)).1 = (coconesHomEquiv S a g).1 ≫ constantSliceRestrict x u := by
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  rw [homEquiv_coconesHomEquiv, homEquiv_constantSliceRestrict, homEquiv_coconesHomEquiv]
  change (simplicialUndercategoryHomEquiv a S' ((u ≫ g) ≫ _)).val = _
  rw [Category.assoc, simplicialUndercategoryHomEquiv_naturality]
  rfl

/-- Restriction of cocones along a map of shapes. -/
private abbrev coconesRestrict {a : T ⟶ C} {a' : T' ⟶ C} (k : T' ⟶ T) (h : k ≫ a = a') :
    coconesTo x a ⟶ coconesTo x a' :=
  simplicialUndercategoryFiberRestrictTo a k h _

private theorem coconesHomEquiv_restrict {a : T ⟶ C} {a' : T' ⟶ C} (k : T' ⟶ T) (h : k ≫ a = a')
    (g : S ⟶ coconesTo x a) :
    (coconesHomEquiv S a' (g ≫ coconesRestrict k h)).1 = k ≫ (coconesHomEquiv S a g).1 := by
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  rw [homEquiv_coconesHomEquiv, simplicialUndercategoryFiberHomEquiv_restrict,
    simplicialOvercategoryHomEquiv_naturality, homEquiv_coconesHomEquiv]

private theorem const_injective {X : SSet.{u}} {a b : X _⦋0⦌}
    (h : (SSet.const a : (Δ[0] : SSet.{u}) ⟶ X) = SSet.const b) : a = b := by
  have h' := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'

/-- The point of the space of cocones given by a diagram in the slice over `x`. -/
private def coconePoint (f : T ⟶ constSlice x Δ[0]) :
    (coconesTo x (f ≫ simplicialOvercategoryProjection _)) _⦋0⦌ :=
  SSet.yonedaEquiv ((coconesHomEquiv _ _).symm ⟨f, rfl⟩)

private theorem coconesHomEquiv_const_coconePoint (f : T ⟶ constSlice x Δ[0]) :
    (coconesHomEquiv Δ[0] _ (SSet.const (coconePoint f))).1 = f := by
  have h : SSet.const (coconePoint f) = (coconesHomEquiv Δ[0] _).symm ⟨f, rfl⟩ :=
    (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
  exact congrArg Subtype.val ((congrArg _ h).trans (Equiv.apply_symm_apply _ _))

/-- A map which sends `k` to the point `f` is a lift of `f` along the restriction to `k`. -/
private theorem app_eq_coconePoint_iff (f : T ⟶ constSlice x Δ[0]) (k : S _⦋0⦌)
    (g : S ⟶ coconesTo x (f ≫ simplicialOvercategoryProjection _)) :
    g.app (op ⦋0⦌) k = coconePoint f ↔
      (coconesHomEquiv S _ g).1 ≫ constantSliceRestrict x (SSet.const k) = f := by
  rw [← coconesHomEquiv_precomp, SSet.const_comp]
  constructor
  · intro h
    rw [h, coconesHomEquiv_const_coconePoint]
  · intro h
    have h' := (coconesHomEquiv _ _).injective
      (Subtype.ext (h.trans (coconesHomEquiv_const_coconePoint f).symm))
    exact const_injective h'

private theorem coconesRestrict_app_coconePoint {f : T ⟶ constSlice x Δ[0]}
    {f' : T' ⟶ constSlice x Δ[0]} (k : T' ⟶ T) (h : k ≫ f = f') :
    (coconesRestrict (x := x) k (by rw [← Category.assoc, h])).app (op ⦋0⦌) (coconePoint f) =
      coconePoint f' := by
  have h' : (SSet.const ((coconesRestrict (x := x) (a' := f' ≫ simplicialOvercategoryProjection _)
      k (by rw [← Category.assoc, h])).app (op ⦋0⦌) (coconePoint f)) : (Δ[0] : SSet.{u}) ⟶ _) =
      SSet.const (coconePoint f') := by
    apply (coconesHomEquiv _ _).injective
    apply Subtype.ext
    rw [← SSet.const_comp, coconesHomEquiv_restrict, coconesHomEquiv_const_coconePoint,
      coconesHomEquiv_const_coconePoint, h]
  exact const_injective h'

end Fibre

/-! ### Maps to the evaluation of a cotensor -/

section Evaluation

variable {C S : SSet.{u}} {x : C _⦋0⦌}

/-- Let `d : y ⟶ x` be an object of the slice over `x`. This is the space of morphisms from `y` to
`x`, the strict fibre of `C_{y/} ⟶ C` over `x`. -/
abbrev sliceObjectMaps (d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    SSet.{u} :=
  coconesTo x (SSet.yonedaEquiv.symm d ≫ simplicialOvercategoryProjection _)

/-- The object `d : y ⟶ x` of the slice, as a point of the space of morphisms from `y` to `x`. -/
def sliceObjectPoint (d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    (sliceObjectMaps d) _⦋0⦌ :=
  coconePoint (SSet.yonedaEquiv.symm d)

instance [C.Quasicategory] {T : SSet.{u}} (a : T ⟶ C) : (coconesTo x a).KanComplex :=
  kanComplex_simplicialUndercategoryFiber _ _

/-- The object of the slice over the constant diagram given by a map to the space of morphisms. -/
private def liftVertex {d : (constSlice x Δ[0]) _⦋0⦌} (g : S ⟶ sliceObjectMaps d) :
    (constSlice x S) _⦋0⦌ :=
  SSet.yonedaEquiv (coconesHomEquiv S _ g).1

private theorem constantSliceRestrict_liftVertex {S' : SSet.{u}} {d : (constSlice x Δ[0]) _⦋0⦌}
    (g : S ⟶ sliceObjectMaps d) (u : S' ⟶ S) :
    (constantSliceRestrict x u).app (op ⦋0⦌) (liftVertex g) = liftVertex (u ≫ g) := by
  rw [liftVertex, liftVertex, coconesHomEquiv_precomp, SSet.yonedaEquiv_comp]

private theorem liftVertex_const_sliceObjectPoint (d : (constSlice x Δ[0]) _⦋0⦌) :
    liftVertex (SSet.const (sliceObjectPoint d) : (Δ[0] : SSet.{u}) ⟶ _) = d :=
  (congrArg SSet.yonedaEquiv (coconesHomEquiv_const_coconePoint _)).trans
    (Equiv.apply_symm_apply _ _)

private theorem restrict_liftVertex {d : (constSlice x Δ[0]) _⦋0⦌} {k : S _⦋0⦌}
    {g : S ⟶ sliceObjectMaps d} (hg : g.app (op ⦋0⦌) k = sliceObjectPoint d) :
    (constantSliceRestrict x (SSet.const k)).app (op ⦋0⦌) (liftVertex g) = d := by
  rw [liftVertex, ← SSet.yonedaEquiv_comp, (app_eq_coconePoint_iff _ k g).1 hg,
    Equiv.apply_symm_apply]

variable [C.Quasicategory]

private instance : (simplicialOvercategory (SSet.const x : S ⟶ C)).Quasicategory :=
  quasicategory_simplicialOvercategory _

/-- The morphism of the slice over `x` given by a pointed map from `S` to a space of morphisms. -/
private def evaluationClass {Q : (constSlice x S) _⦋0⦌} (hQ : IsFinal _ Q) {k : S _⦋0⦌}
    {d : (constSlice x Δ[0]) _⦋0⦌} {g : S ⟶ sliceObjectMaps d}
    (hg : g.app (op ⦋0⦌) k = sliceObjectPoint d) : HomotopyCategory.mk d ⟶
      HomotopyCategory.mk ((constantSliceRestrict x (SSet.const k)).app (op ⦋0⦌) Q) :=
  finalClass hQ (restrict_liftVertex hg)

omit [C.Quasicategory] in
private theorem constantSliceRestrict_app_app {S' S'' : SSet.{u}} (u : S' ⟶ S) (u' : S'' ⟶ S')
    {n : ℕ} (v : (constSlice x S) _⦋n⦌) :
    (constantSliceRestrict x u').app (op ⦋n⦌) ((constantSliceRestrict x u).app (op ⦋n⦌) v) =
      (constantSliceRestrict x (u' ≫ u)).app (op ⦋n⦌) v :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (constantSliceRestrict_comp x u u') (op ⦋n⦌)) v

omit [C.Quasicategory] in
private theorem constantInterval_restrict_app (i : (Δ[1] : SSet.{u}) _⦋0⦌) {n : ℕ}
    (v : (constSlice x Δ[0]) _⦋n⦌) :
    (constantSliceRestrict x (SSet.const i)).app (op ⦋n⦌) ((constantInterval x).app (op ⦋n⦌) v) =
      v :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (constantInterval_restrict x i) (op ⦋n⦌)) v

/-- Pointed homotopic maps give the same morphism. -/
private theorem evaluationClass_eq_of_homotopy {Q : (constSlice x S) _⦋0⦌} (hQ : IsFinal _ Q)
    {k : S _⦋0⦌} {d : (constSlice x Δ[0]) _⦋0⦌} (H : S ⊗ Δ[1] ⟶ sliceObjectMaps d)
    (hH : lift (SSet.const k) (𝟙 Δ[1]) ≫ H = SSet.const (sliceObjectPoint d)) {g g' : S ⟶ _}
    (hg : g.app (op ⦋0⦌) k = sliceObjectPoint d) (hg' : g'.app (op ⦋0⦌) k = sliceObjectPoint d)
    (h₀ : ι₀ ≫ H = g) (h₁ : ι₁ ≫ H = g') : evaluationClass hQ hg = evaluationClass hQ hg' := by
  let j : (Δ[1] : SSet.{u}) ⟶ S ⊗ Δ[1] := lift (SSet.const k) (𝟙 Δ[1])
  let c := constantInterval x
  let r := constantSliceRestrict x (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S)
  let ι (i : (Δ[1] : SSet.{u}) _⦋0⦌) : S ⟶ S ⊗ Δ[1] := lift (𝟙 S) (SSet.const i)
  let Q' := (constantSliceRestrict x (fst S Δ[1])).app (op ⦋0⦌) Q
  have hιQ (i) : (constantSliceRestrict x (ι i)).app (op ⦋0⦌) Q' = Q := by
    rw [constantSliceRestrict_app_app, lift_fst, constantSliceRestrict_id]
    rfl
  have hQ' : IsFinal _ Q' := by
    refine (Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations _
      (Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne _
        (LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialCylinderEndpoint S)
          (SSet.comp_const _ _)) _).2 ?_
    exact (hιQ (stdSimplex.obj₀Equiv.symm 0)).symm ▸ hQ
  obtain ⟨e⟩ := exists_edge_of_isFinal hQ' (liftVertex H)
  have hw : (constantSliceRestrict x j).app (op ⦋0⦌) (liftVertex H) = c.app (op ⦋0⦌) d := by
    refine Eq.trans ?_ (congrArg (c.app (op ⦋0⦌)) (liftVertex_const_sliceObjectPoint d))
    refine Eq.trans ?_ (constantSliceRestrict_liftVertex _ _).symm
    rw [constantSliceRestrict_liftVertex, hH, SSet.comp_const]
  have hw' : (constantSliceRestrict x j).app (op ⦋0⦌) Q' = c.app (op ⦋0⦌) (r.app (op ⦋0⦌) Q) := by
    dsimp only [Q', c, r, constantInterval]
    rw [constantSliceRestrict_app_app, constantSliceRestrict_app_app, lift_fst, SSet.comp_const]
  let m := (e.map (constantSliceRestrict x j)).ofEq hw hw'
  obtain ⟨μ, hμ⟩ : ∃ μ : Edge d (r.app (op ⦋0⦌) Q), homMk (μ.map c) = homMk m := by
    have hc := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences c).2
      (categoricalEquivalences_constantInterval x)
    let : (mapHomotopyCategory c).IsEquivalence := hc.isEquivalence_mapHomotopyCategory
    obtain ⟨φ, hφ⟩ := (mapHomotopyCategory c).map_surjective (X := HomotopyCategory.mk d)
      (Y := HomotopyCategory.mk (r.app (op ⦋0⦌) Q)) (homMk m)
    obtain ⟨μ, rfl⟩ := SliceClassification.exists_homMk_eq φ
    exact ⟨μ, hφ⟩
  have key (i : (Δ[1] : SSet.{u}) _⦋0⦌) {g : S ⟶ sliceObjectMaps d}
      (hg : g.app (op ⦋0⦌) k = sliceObjectPoint d) (h : ι i ≫ H = g) :
      evaluationClass hQ hg = homMk μ := by
    subst h
    let e' := (e.map (constantSliceRestrict x (ι i))).ofEq
      (constantSliceRestrict_liftVertex H (ι i)) (hιQ i)
    rw [evaluationClass, finalClass_eq hQ _ e']
    have h₁ := homMk_map_ofEq_congr hμ (r := constantSliceRestrict x (SSet.const i))
      (constantInterval_restrict_app i d) (constantInterval_restrict_app i _)
    refine Eq.trans (congrArg homMk (Edge.ext ?_)) (h₁.symm.trans (congrArg homMk (Edge.ext
      (constantInterval_restrict_app i μ.edge))))
    refine (constantSliceRestrict_app_app _ _ _).trans
      (Eq.trans ?_ (constantSliceRestrict_app_app _ _ _).symm)
    congr 3
  rw [key _ hg h₀, key _ hg' h₁]

private theorem exists_evaluationClass_eq {Q : (constSlice x S) _⦋0⦌} (hQ : IsFinal _ Q)
    {k : S _⦋0⦌} {d : (constSlice x Δ[0]) _⦋0⦌} (m : HomotopyCategory.mk d ⟶
      HomotopyCategory.mk ((constantSliceRestrict x (SSet.const k)).app (op ⦋0⦌) Q)) :
    ∃ (g : S ⟶ sliceObjectMaps d) (hg : g.app (op ⦋0⦌) k = sliceObjectPoint d),
      evaluationClass hQ hg = m := by
  have : Mono (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S) := stdSimplex.isTerminalObj₀.mono_from _
  obtain ⟨v, hv, rfl⟩ := exists_finalClass_eq
    (isRightFibration_simplicialOvercategoryRestrict _ _) hQ m
  have hv' : SSet.yonedaEquiv.symm v ≫ constantSliceRestrict x (SSet.const k) =
      SSet.yonedaEquiv.symm d := (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ hv)
  let g := (coconesHomEquiv S _).symm ⟨SSet.yonedaEquiv.symm v, show _ =
    SSet.yonedaEquiv.symm d ≫ simplicialOvercategoryProjection _ by
      rw [← hv', Category.assoc, constantSliceRestrict, simplicialOvercategoryRestrict_projection]⟩
  have hg : coconesHomEquiv S _ g = ⟨SSet.yonedaEquiv.symm v, _⟩ := Equiv.apply_symm_apply _ _
  have hgv : liftVertex g = v :=
    (congrArg (fun z ↦ SSet.yonedaEquiv z.1) hg).trans (Equiv.apply_symm_apply _ _)
  have hgk : g.app (op ⦋0⦌) k = sliceObjectPoint d :=
    (app_eq_coconePoint_iff _ k g).2 ((congrArg (·.1 ≫ _) hg).trans hv')
  refine ⟨g, hgk, ?_⟩
  obtain ⟨e⟩ := exists_edge_of_isFinal hQ (liftVertex g)
  have key {w : (constSlice x S) _⦋0⦌} (h : w = v)
      (hw : (constantSliceRestrict x (SSet.const k)).app (op ⦋0⦌) w = d) :
      finalClass hQ hw = finalClass hQ hv := by
    subst h
    rfl
  exact key hgv _

/-! ### Edges of the slice -/

section Edges

variable {d d' : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}

omit [C.Quasicategory] in
private theorem edge_src (f : Edge d' d) : stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm f.edge ≫
    simplicialOvercategoryProjection _ = SSet.yonedaEquiv.symm d' ≫
      simplicialOvercategoryProjection _ := by
  rw [← Category.assoc, f.δ_one_yonedaEquiv_symm]

omit [C.Quasicategory] in
private theorem edge_tgt (f : Edge d' d) : stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm f.edge ≫
    simplicialOvercategoryProjection _ = SSet.yonedaEquiv.symm d ≫
      simplicialOvercategoryProjection _ := by
  rw [← Category.assoc, f.δ_zero_yonedaEquiv_symm]

/-- Cocones under the morphism of `C` below `f : d' ⟶ d`. -/
private abbrev sliceEdgeMaps (f : Edge d' d) : SSet.{u} :=
  coconesTo x (SSet.yonedaEquiv.symm f.edge ≫ simplicialOvercategoryProjection _)

private abbrev sliceEdgeSrc (f : Edge d' d) : sliceEdgeMaps f ⟶ sliceObjectMaps d' :=
  coconesRestrict (stdSimplex.δ 1) (edge_src f)

private abbrev sliceEdgeTgt (f : Edge d' d) : sliceEdgeMaps f ⟶ sliceObjectMaps d :=
  coconesRestrict (stdSimplex.δ 0) (edge_tgt f)

private abbrev sliceEdgePoint (f : Edge d' d) : (sliceEdgeMaps f) _⦋0⦌ :=
  coconePoint (SSet.yonedaEquiv.symm f.edge)

omit [C.Quasicategory] in
private theorem sliceEdgeSrc_point (f : Edge d' d) :
    (sliceEdgeSrc f).app (op ⦋0⦌) (sliceEdgePoint f) = sliceObjectPoint d' :=
  coconesRestrict_app_coconePoint _ f.δ_one_yonedaEquiv_symm

omit [C.Quasicategory] in
private theorem sliceEdgeTgt_point (f : Edge d' d) :
    (sliceEdgeTgt f).app (op ⦋0⦌) (sliceEdgePoint f) = sliceObjectPoint d :=
  coconesRestrict_app_coconePoint _ f.δ_zero_yonedaEquiv_symm

private theorem trivialKanFibrations_sliceEdgeTgt (f : Edge d' d) :
    trivialKanFibrations (sliceEdgeTgt f) := by
  have key {T T' : SSet.{u}} {a : T ⟶ C} {a' : T' ⟶ C} (k : T' ⟶ T) (h : k ≫ a = a')
      (hk : IsRightAnodyne k) : trivialKanFibrations (coconesRestrict (x := x) k h) := by
    subst h
    exact trivialKanFibrations_simplicialUndercategoryFiberRestrict _ _ hk _
  exact key _ _ ((isRightAnodyne_iff_rightAnodyneExtensions _).2
    rightAnodyneExtensions_terminalEndpoint)

/-- Precomposition with a morphism of the slice. -/
private theorem homMk_comp_evaluationClass {Q : (constSlice x S) _⦋0⦌} (hQ : IsFinal _ Q)
    {k : S _⦋0⦌} (f : Edge d' d) {G : S ⟶ sliceEdgeMaps f}
    (hG : G.app (op ⦋0⦌) k = sliceEdgePoint f) {g : S ⟶ sliceObjectMaps d}
    {g' : S ⟶ sliceObjectMaps d'} (h : G ≫ sliceEdgeTgt f = g) (h' : G ≫ sliceEdgeSrc f = g')
    (hg : g.app (op ⦋0⦌) k = sliceObjectPoint d) (hg' : g'.app (op ⦋0⦌) k = sliceObjectPoint d') :
    homMk f ≫ evaluationClass hQ hg = evaluationClass hQ hg' := by
  subst h h'
  refine homMk_comp_finalClass hQ _ _ (Edge.mk (SSet.yonedaEquiv (coconesHomEquiv S _ G).1)
    ?_ ?_) f ?_
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← coconesHomEquiv_restrict (stdSimplex.δ 1) (edge_src f)]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← coconesHomEquiv_restrict (stdSimplex.δ 0) (edge_tgt f)]
    rfl
  · change (constantSliceRestrict x (SSet.const k)).app (op ⦋1⦌) (SSet.yonedaEquiv _) = _
    rw [← SSet.yonedaEquiv_comp, (app_eq_coconePoint_iff _ k G).1 hG, Equiv.apply_symm_apply]

/-- Two pointed maps with the same class are the ends of a family of cocones. -/
private theorem exists_family_of_evaluationClass_eq {Q : (constSlice x S) _⦋0⦌}
    (hQ : IsFinal _ Q) {k : S _⦋0⦌} {g g' : S ⟶ sliceObjectMaps d}
    (hg : g.app (op ⦋0⦌) k = sliceObjectPoint d) (hg' : g'.app (op ⦋0⦌) k = sliceObjectPoint d)
    (h : evaluationClass hQ hg = evaluationClass hQ hg') :
    ∃ G : S ⟶ sliceEdgeMaps (Edge.id d), G.app (op ⦋0⦌) k = sliceEdgePoint (Edge.id d) ∧
      G ≫ sliceEdgeSrc _ = g ∧ G ≫ sliceEdgeTgt _ = g' := by
  have : Mono (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S) := stdSimplex.isTerminalObj₀.mono_from _
  obtain ⟨e, he⟩ := exists_edge_of_finalClass_eq
    (isRightFibration_simplicialOvercategoryRestrict _ _) hQ _ _ h
  have he' : SSet.yonedaEquiv.symm e.edge ≫ constantSliceRestrict x (SSet.const k) =
      SSet.yonedaEquiv.symm (Edge.id d).edge :=
    (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ he)
  let G := (coconesHomEquiv S _).symm ⟨SSet.yonedaEquiv.symm e.edge, show _ =
    SSet.yonedaEquiv.symm (Edge.id d).edge ≫ simplicialOvercategoryProjection _ by
      rw [← he', Category.assoc, constantSliceRestrict, simplicialOvercategoryRestrict_projection]⟩
  have hG : coconesHomEquiv S _ G = ⟨SSet.yonedaEquiv.symm e.edge, _⟩ :=
    Equiv.apply_symm_apply _ _
  refine ⟨G, (app_eq_coconePoint_iff _ k G).2 ((congrArg (·.1 ≫ _) hG).trans he'), ?_, ?_⟩
  · apply (coconesHomEquiv S _).injective
    apply Subtype.ext
    rw [coconesHomEquiv_restrict, hG, e.δ_one_yonedaEquiv_symm]
    exact Equiv.symm_apply_apply _ _
  · apply (coconesHomEquiv S _).injective
    apply Subtype.ext
    rw [coconesHomEquiv_restrict, hG, e.δ_zero_yonedaEquiv_symm]
    exact Equiv.symm_apply_apply _ _

/-- A section of the restriction to the target. -/
private theorem exists_section_sliceEdgeTgt (f : Edge d' d) :
    ∃ s : sliceObjectMaps d ⟶ sliceEdgeMaps f, s ≫ sliceEdgeTgt f = 𝟙 _ ∧
      s.app (op ⦋0⦌) (sliceObjectPoint d) = sliceEdgePoint f := by
  have hf := trivialKanFibrations_sliceEdgeTgt f
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf
  have := hf (SSet.const (sliceObjectPoint d) : (Δ[0] : SSet.{u}) ⟶ _)
    (stdSimplex.isTerminalObj₀.mono_from _)
  have sq : CommSq (SSet.const (sliceEdgePoint f)) (SSet.const (sliceObjectPoint d) :
      (Δ[0] : SSet.{u}) ⟶ _) (sliceEdgeTgt f) (𝟙 _) := ⟨by
    rw [SSet.const_comp, sliceEdgeTgt_point, Category.comp_id]⟩
  exact ⟨sq.lift, sq.fac_right, const_injective (by rw [← SSet.const_comp, sq.fac_left])⟩

omit [C.Quasicategory] in
/-- The restrictions of cocones under the identity of `d` to the source and to the target have a
common section. -/
private theorem exists_common_section (d : (constSlice x Δ[0]) _⦋0⦌) :
    ∃ σ : sliceObjectMaps d ⟶ sliceEdgeMaps (Edge.id d), σ ≫ sliceEdgeSrc (Edge.id d) = 𝟙 _ ∧
      σ ≫ sliceEdgeTgt (Edge.id d) = 𝟙 _ ∧
      σ.app (op ⦋0⦌) (sliceObjectPoint d) = sliceEdgePoint (Edge.id d) := by
  have h : stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm d =
      SSet.yonedaEquiv.symm (Edge.id d).edge := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Edge.id_edge]
  have h' : stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm d ≫
      simplicialOvercategoryProjection _ = SSet.yonedaEquiv.symm (Edge.id d).edge ≫
        simplicialOvercategoryProjection _ := by rw [← Category.assoc, h]
  refine ⟨coconesRestrict _ h', ?_, ?_, coconesRestrict_app_coconePoint _ h⟩
  all_goals
    apply (coconesHomEquiv _ _).injective
    apply Subtype.ext
    rw [coconesHomEquiv_restrict, ← Category.id_comp (coconesRestrict _ h'),
      coconesHomEquiv_restrict, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (_ ≫ stdSimplex.σ (0 : Fin 1)) (𝟙 _), Category.id_comp]

end Edges

end Evaluation

/-! ### Maps to the evaluation of the cotensor with a sphere -/

section Spheres

open SimplicialHomotopyGroup

variable {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌} {n : ℕ}
  {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
  {d d' : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}

private theorem homMk_comp_eqToHom {D : SSet.{u}} {a b b' : D _⦋0⦌} (e : Edge a b) (h : b = b') :
    homMk e ≫ eqToHom (congrArg HomotopyCategory.mk h) = homMk (e.ofEq rfl h) := by
  subst h
  exact Category.comp_id _

omit [C.Quasicategory] in
private theorem restrict_eq_cotensorEvaluation {S : SSet.{u}}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (k : S _⦋0⦌) : (constantSliceRestrict x (SSet.const k)).app (op ⦋0⦌) (coneSliceVertex q hq) =
      cotensorEvaluation q hq k :=
  constantSliceRestrict_coneSliceVertex _ hq

variable (d) in
/-- Let `q` be a limit cone on the constant diagram at `x` of shape `Sⁿ = ∂Δ[n + 1]`, so that its
evaluation at the last vertex is the object `x ^ Sⁿ ⟶ x` of the slice. Let `d : y ⟶ x` be an object
of the slice. This is the map from the homotopy group of the space of morphisms `y ⟶ x` at the
point `d` to the set of homotopy classes of maps from `d` to `x ^ Sⁿ ⟶ x` in the slice. See
`sphereEvaluationHom_sphereClass` for its characterization. -/
def sphereEvaluationHom (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q) :
    SimplicialHomotopyGroup (sliceObjectMaps d) n (sliceObjectPoint d) →
      (HomotopyCategory.mk d ⟶
        HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex n))) :=
  sphereClassLift
    (fun _ hg ↦ evaluationClass (isFinal_coneSliceVertex hlim hq) hg ≫
      eqToHom (congrArg HomotopyCategory.mk (restrict_eq_cotensorEvaluation hq _)))
    fun _ _ hg hg' H h₀ h₁ hH ↦ congrArg (· ≫ eqToHom _)
      (evaluationClass_eq_of_homotopy _ H hH hg hg' h₀ h₁)

private theorem sphereEvaluationHom_apply (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hlim : IsLimitDiagram q) {g : (∂Δ[n + 1] : SSet.{u}) ⟶ sliceObjectMaps d}
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex n) = sliceObjectPoint d) :
    sphereEvaluationHom d hq hlim (sphereClass g hg) =
      evaluationClass (isFinal_coneSliceVertex hlim hq) hg ≫
        eqToHom (congrArg HomotopyCategory.mk (restrict_eq_cotensorEvaluation hq _)) :=
  sphereClassLift_sphereClass _ _ _ _

omit [C.Quasicategory] in
private theorem liftVertex_eq_coneSliceVertex {S : SSet.{u}} (g : S ⟶ sliceObjectMaps d) :
    liftVertex g = coneSliceVertex (simplicialUndercategoryFiberHomEquiv _ _ S g).1
      ((simplicialUndercategoryFiberHomEquiv _ _ S g).2.2.trans (SSet.comp_const _ _)) := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [coneSliceVertex, Equiv.apply_symm_apply, simplicialOvercategoryVertexEquiv_apply_val,
    liftVertex, Equiv.symm_apply_apply, homEquiv_coconesHomEquiv]

/-- **Characterization of `sphereEvaluationHom`.** A map `g` from the sphere to the space of
morphisms `y ⟶ x` is a cone on the constant diagram at `x` with cone point `y`. Let `e` be a
morphism from this cone to the limit cone `q`. The class of `g` is sent to the restriction of `e` to
the base point of the sphere. -/
theorem sphereEvaluationHom_sphereClass (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hlim : IsLimitDiagram q) {g : (∂Δ[n + 1] : SSet.{u}) ⟶ sliceObjectMaps d}
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex n) = sliceObjectPoint d)
    (e : Edge (coneSliceVertex (simplicialUndercategoryFiberHomEquiv _ _ _ g).1
      ((simplicialUndercategoryFiberHomEquiv _ _ _ g).2.2.trans (SSet.comp_const _ _)))
        (coneSliceVertex q hq))
    (f : Edge d (cotensorEvaluation q hq (boundaryLastVertex n)))
    (hf : (e.map (constantSliceRestrict x (SSet.const (boundaryLastVertex n)))).edge = f.edge) :
    sphereEvaluationHom d hq hlim (sphereClass g hg) = homMk f := by
  rw [sphereEvaluationHom_apply, evaluationClass, finalClass_eq _ _
    (e.ofEq (liftVertex_eq_coneSliceVertex g).symm rfl)]
  exact (homMk_comp_eqToHom _ (restrict_eq_cotensorEvaluation hq _)).trans
    (congrArg homMk (Edge.ext hf))

/-- **Naturality.** Precomposition with a morphism `f : d' ⟶ d` of the slice corresponds to the map
of homotopy groups induced by a map of the spaces of morphisms, which does not depend on `n`. -/
theorem exists_homMk_comp_sphereEvaluationHom (f : Edge d' d) :
    ∃ (φ : sliceObjectMaps d ⟶ sliceObjectMaps d')
      (hφ : φ.app (op ⦋0⦌) (sliceObjectPoint d) = sliceObjectPoint d'),
      ∀ {n : ℕ} {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
        (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
        (a : SimplicialHomotopyGroup (sliceObjectMaps d) n (sliceObjectPoint d)),
        homMk f ≫ sphereEvaluationHom d hq hlim a =
          sphereEvaluationHom d' hq hlim (SimplicialHomotopyGroup.map φ _ hφ a) := by
  obtain ⟨s, hs, hs'⟩ := exists_section_sliceEdgeTgt f
  refine ⟨s ≫ sliceEdgeSrc f, (congrArg ((sliceEdgeSrc f).app (op ⦋0⦌)) hs').trans
    (sliceEdgeSrc_point f), fun hq hlim a ↦ ?_⟩
  obtain ⟨g, hg, rfl⟩ := exists_sphereClass_eq a
  rw [map_sphereClass, sphereEvaluationHom_apply, sphereEvaluationHom_apply, ← Category.assoc]
  exact congrArg (· ≫ eqToHom _) (homMk_comp_evaluationClass _ f (G := g ≫ s)
    ((congrArg (s.app (op ⦋0⦌)) hg).trans hs') (by rw [Category.assoc, hs, Category.comp_id])
      (Category.assoc _ _ _) _ _)

/-- The neutral element corresponds to the constant map. -/
theorem sphereEvaluationHom_one {κ : simplicialJoin (Δ[1] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
    (h : IsConstantConeMorphism x q κ) (hlim : IsLimitDiagram q) :
    sphereEvaluationHom (overcategoryVertex (Edge.id x)) h.inr_comp_target hlim 1 =
      homMk (h.constantPoint (boundaryLastVertex n)) := by
  have hx : (constantSliceRestrict x (stdSimplex.isTerminalObj₀.from (∂Δ[n + 1] : SSet.{u}))).app
      (op ⦋0⦌) (overcategoryVertex (Edge.id x)) =
      coneSliceVertex (SSet.const x) (SSet.comp_const (simplicialJoinInr _ _) x) := by
    rw [← coneSliceVertex_const]
    refine (constantSliceRestrict_coneSliceVertex _ _).trans ?_
    congr 1
  have hv : liftVertex (SSet.const (sliceObjectPoint (overcategoryVertex (Edge.id x))) :
      (∂Δ[n + 1] : SSet.{u}) ⟶ _) =
        coneSliceVertex (SSet.const x) (SSet.comp_const (simplicialJoinInr _ _) x) := by
    rw [← hx]
    refine Eq.trans ?_ (congrArg _ (liftVertex_const_sliceObjectPoint _))
    rw [constantSliceRestrict_liftVertex, SSet.comp_const]
  rw [← sphereClass_const, sphereEvaluationHom_apply, evaluationClass,
    finalClass_eq _ _ (h.coneEdge.ofEq hv.symm rfl)]
  exact (homMk_comp_eqToHom _ (restrict_eq_cotensorEvaluation h.inr_comp_target _)).trans
    (congrArg homMk (Edge.ext (h.map_coneEdge_edge _)))

/-- For `n > 0` the homotopy group of the space of morphisms `y ⟶ x` is the set of homotopy classes
of maps in the slice from `y ⟶ x` to the evaluation `x ^ Sⁿ ⟶ x`. -/
theorem bijective_sphereEvaluationHom
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q) :
    Function.Bijective (sphereEvaluationHom d hq hlim) := by
  refine ⟨fun a a' haa' ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨g, hg, rfl⟩ := exists_sphereClass_eq a
    obtain ⟨g', hg', rfl⟩ := exists_sphereClass_eq a'
    rw [sphereEvaluationHom_apply, sphereEvaluationHom_apply] at haa'
    replace haa' := (cancel_mono _).1 haa'
    obtain ⟨G, hG, rfl, rfl⟩ := exists_family_of_evaluationClass_eq _ hg hg' haa'
    obtain ⟨σ, h₀, h₁, hσ⟩ := exists_common_section d
    let c := sphereClass G hG
    have hc : SimplicialHomotopyGroup.map σ _ hσ
        (SimplicialHomotopyGroup.map (sliceEdgeTgt (Edge.id d)) _ (sliceEdgeTgt_point _) c) =
          c := by
      apply map_injective_of_trivialKanFibrations (trivialKanFibrations_sliceEdgeTgt (Edge.id d)) _
        (sliceEdgeTgt_point _)
      rw [← map_comp]
      simp only [h₁]
      exact map_id _
    rw [← map_sphereClass (sliceEdgeSrc _) _ (sliceEdgeSrc_point _) G hG,
      ← map_sphereClass (sliceEdgeTgt _) _ (sliceEdgeTgt_point _) G hG]
    change SimplicialHomotopyGroup.map _ _ _ c = _
    rw [← hc, ← map_comp]
    simp only [h₀]
    exact map_id _
  · obtain ⟨g, hg, h⟩ := exists_evaluationClass_eq (isFinal_coneSliceVertex hlim hq)
      (m ≫ eqToHom (congrArg HomotopyCategory.mk
        (restrict_eq_cotensorEvaluation hq _)).symm)
    refine ⟨sphereClass g hg, ?_⟩
    rw [sphereEvaluationHom_apply, h]
    exact (Category.assoc _ _ _).trans
      ((congrArg (m ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _))

end Spheres

end

end HigherToposTheory
