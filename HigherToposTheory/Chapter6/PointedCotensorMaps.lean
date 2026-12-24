module

public import HigherToposTheory.Chapter6.ConstantConeMappingSets
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import all HigherToposTheory.Chapter6.ConstantConeMappingSets

/-!
# Maps of cotensors induced by pointed maps

Let `x` be an object of a quasicategory `C` and `S` a simplicial set with a vertex `k`. Let `q` be a
limit cone on the constant diagram at `x` of shape `S`. Evaluation at `k` is an object `x ^ S ⟶ x`
of the slice over `x`. We describe the maps between these objects in the homotopy category of the
slice, see the text after [HTT Definition
6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676) (April 9, 2017, printed p. 658).

- `cotensorClass g`: the map from `d : y ⟶ x` to `x ^ S ⟶ x` given by a pointed map `g` from `S` to
  the space of morphisms from `y` to `x`. Every map is of this form (`exists_cotensorClass_eq`). For
  spheres this is `sphereEvaluationHom` (`sphereEvaluationHom_sphereClass_eq_cotensorClass`).
- `cotensorMap u`: the map `x ^ S ⟶ x ^ S'` induced by a pointed map `u : S' ⟶ S`.
- `IsCotensorMap j c m`: the map `m : x ^ W ⟶ x ^ S` is induced by the pointed maps `c : S ⟶ R` and
  `j : W ⟶ R`. If `j` is anodyne, then `c` and `j` represent a map from `S` to `W` in the homotopy
  category of pointed spaces, and there is at most one such `m` (`IsCotensorMap.eq`).
- `isIso_lift_cotensorMap`: the cotensor `x ^ (S₁ ∨ S₂)` with a wedge is the product of `x ^ S₁` and
  `x ^ S₂` in the homotopy category of the slice. This is the pullback square of HTT, printed p.
  658, in the homotopy category.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

variable {C S S' : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌}
  {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} {q' : simplicialJoin (Δ[0] : SSet.{u}) S' ⟶ C}
  {k : S _⦋0⦌} {k' : S' _⦋0⦌}
  {d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}

/-! ### Maps to a cotensor -/

/-- Let `d : y ⟶ x` be an object of the slice, and let `g` be a map from `S` to the space of
morphisms from `y` to `x` which sends `k` to `d`. This is the corresponding map from `d` to the
evaluation `x ^ S ⟶ x` at `k`. See `cotensorClass_eq_homMk` for its characterization. -/
def cotensorClass (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    (g : S ⟶ sliceObjectMaps d) (hg : g.app (op ⦋0⦌) k = sliceObjectPoint d) :
    HomotopyCategory.mk d ⟶ HomotopyCategory.mk (cotensorEvaluation q hq k) :=
  evaluationClass (isFinal_coneSliceVertex hlim hq) hg ≫
    eqToHom (congrArg HomotopyCategory.mk (restrict_eq_cotensorEvaluation hq _))

/-- **Characterization of `cotensorClass`.** A map `g` from `S` to the space of morphisms `y ⟶ x` is
a cone on the constant diagram at `x` with cone point `y`. Let `e` be a morphism from this cone to
the limit cone `q`. Then `cotensorClass g` is the restriction of `e` to the vertex `k`. -/
theorem cotensorClass_eq_homMk (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hlim : IsLimitDiagram q) {g : S ⟶ sliceObjectMaps d}
    (hg : g.app (op ⦋0⦌) k = sliceObjectPoint d)
    (e : Edge (coneSliceVertex (simplicialUndercategoryFiberHomEquiv _ _ _ g).1
      ((simplicialUndercategoryFiberHomEquiv _ _ _ g).2.2.trans (SSet.comp_const _ _)))
        (coneSliceVertex q hq))
    (f : Edge d (cotensorEvaluation q hq k))
    (hf : (e.map (constantSliceRestrict x (SSet.const k))).edge = f.edge) :
    cotensorClass hq hlim g hg = homMk f := by
  rw [cotensorClass, evaluationClass, finalClass_eq _ _
    (e.ofEq (liftVertex_eq_coneSliceVertex g).symm rfl)]
  exact (homMk_comp_eqToHom _ (restrict_eq_cotensorEvaluation hq _)).trans
    (congrArg homMk (Edge.ext hf))

theorem sphereEvaluationHom_sphereClass_eq_cotensorClass {n : ℕ}
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    {g : (∂Δ[n + 1] : SSet.{u}) ⟶ sliceObjectMaps d}
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex n) = sliceObjectPoint d) :
    sphereEvaluationHom d hq hlim (SimplicialHomotopyGroup.sphereClass g hg) =
      cotensorClass hq hlim g hg :=
  sphereEvaluationHom_apply hq hlim hg

/-- Every map to `x ^ S ⟶ x` is given by a pointed map to a space of morphisms. -/
theorem exists_cotensorClass_eq (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hlim : IsLimitDiagram q)
    (m : HomotopyCategory.mk d ⟶ HomotopyCategory.mk (cotensorEvaluation q hq k)) :
    ∃ (g : S ⟶ sliceObjectMaps d) (hg : g.app (op ⦋0⦌) k = sliceObjectPoint d),
      cotensorClass hq hlim g hg = m := by
  obtain ⟨g, hg, h⟩ := exists_evaluationClass_eq (isFinal_coneSliceVertex hlim hq)
    (m ≫ eqToHom (congrArg HomotopyCategory.mk (restrict_eq_cotensorEvaluation hq _)).symm)
  refine ⟨g, hg, ?_⟩
  rw [cotensorClass, h]
  exact (Category.assoc _ _ _).trans
    ((congrArg (m ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _))

/-! ### Maps of cotensors -/

omit [C.Quasicategory] in
private theorem restrict_restrict_coneSliceVertex
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (u : S' ⟶ S) (hu : u.app (op ⦋0⦌) k' = k) :
    (constantSliceRestrict x (SSet.const k')).app (op ⦋0⦌)
      ((constantSliceRestrict x u).app (op ⦋0⦌) (coneSliceVertex q hq)) =
        cotensorEvaluation q hq k := by
  subst hu
  rw [constantSliceRestrict_app_app, SSet.const_comp]
  exact restrict_eq_cotensorEvaluation hq _

/-- The map `x ^ S ⟶ x ^ S'` over `x` induced by a map `u : S' ⟶ S` which sends the vertex `k'` to
`k`. It is characterized by `cotensorClass_comp_cotensorMap`. -/
def cotensorMap (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const x) (hlim' : IsLimitDiagram q')
    (u : S' ⟶ S) (hu : u.app (op ⦋0⦌) k' = k) :
    HomotopyCategory.mk (cotensorEvaluation q hq k) ⟶
      HomotopyCategory.mk (cotensorEvaluation q' hq' k') :=
  finalClass (r := constantSliceRestrict x (SSet.const k'))
      (isFinal_coneSliceVertex hlim' hq') (restrict_restrict_coneSliceVertex hq u hu) ≫
    eqToHom (congrArg HomotopyCategory.mk (restrict_eq_cotensorEvaluation hq' _))

/-- The map `cotensorMap u` corresponds to precomposition with `u`. -/
theorem cotensorClass_comp_cotensorMap (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hlim : IsLimitDiagram q) (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const x)
    (hlim' : IsLimitDiagram q') (u : S' ⟶ S) (hu : u.app (op ⦋0⦌) k' = k)
    (g : S ⟶ sliceObjectMaps d) (hg : g.app (op ⦋0⦌) k = sliceObjectPoint d) :
    cotensorClass hq hlim g hg ≫ cotensorMap hq hq' hlim' u hu =
      cotensorClass hq' hlim' (u ≫ g) ((congrArg (g.app (op ⦋0⦌)) hu).trans hg) := by
  subst hu
  obtain ⟨e⟩ := exists_edge_of_isFinal (isFinal_coneSliceVertex hlim hq) (liftVertex g)
  let f : Edge d (cotensorEvaluation q hq (u.app (op ⦋0⦌) k')) :=
    (e.map (constantSliceRestrict x (SSet.const (u.app (op ⦋0⦌) k')))).ofEq
      (restrict_liftVertex hg) (restrict_eq_cotensorEvaluation hq _)
  have h₁ : cotensorClass hq hlim g hg = homMk f := by
    rw [cotensorClass, evaluationClass, finalClass_eq _ _ e]
    exact homMk_comp_eqToHom _ (restrict_eq_cotensorEvaluation hq _)
  rw [h₁, cotensorMap, cotensorClass, ← Category.assoc]
  refine congrArg (· ≫ eqToHom _) (homMk_comp_finalClass _ _ _
    ((e.map (constantSliceRestrict x u)).ofEq (constantSliceRestrict_liftVertex g u) rfl) f ?_)
  refine (constantSliceRestrict_app_app u (SSet.const k') e.edge).trans ?_
  rw [SSet.const_comp]
  rfl

/-- Let `c : S ⟶ R` and `j : W ⟶ R` be pointed maps. A map `m : x ^ W ⟶ x ^ S` over `x` is induced
by `c` and `j` if it sends the restriction to `W` of a pointed map `G` from `R` to a space of
morphisms to the restriction of `G` to `S`. If `j` is an equivalence, then this is the map induced
by the map `S ⟶ W` in the homotopy category of pointed spaces which `c` and `j` represent. A limit
cone of shape `R` is not needed. -/
@[expose] def IsCotensorMap {W R : SSet.{u}} {w : W _⦋0⦌} {r : R _⦋0⦌}
    {p : simplicialJoin (Δ[0] : SSet.{u}) W ⟶ C} (hp : simplicialJoinInr _ _ ≫ p = SSet.const x)
    (hplim : IsLimitDiagram p) (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hlim : IsLimitDiagram q) (j : W ⟶ R) (hj : j.app (op ⦋0⦌) w = r) (c : S ⟶ R)
    (hc : c.app (op ⦋0⦌) k = r)
    (m : HomotopyCategory.mk (cotensorEvaluation p hp w) ⟶
      HomotopyCategory.mk (cotensorEvaluation q hq k)) : Prop :=
  ∀ ⦃d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌⦄
    (G : R ⟶ sliceObjectMaps d) (hG : G.app (op ⦋0⦌) r = sliceObjectPoint d),
      cotensorClass hp hplim (j ≫ G) ((congrArg (G.app (op ⦋0⦌)) hj).trans hG) ≫ m =
        cotensorClass hq hlim (c ≫ G) ((congrArg (G.app (op ⦋0⦌)) hc).trans hG)

section IsCotensorMap

variable {W R : SSet.{u}} {w : W _⦋0⦌} {r : R _⦋0⦌} {p : simplicialJoin (Δ[0] : SSet.{u}) W ⟶ C}
  {hp : simplicialJoinInr _ _ ≫ p = SSet.const x} {hplim : IsLimitDiagram p}
  {hq : simplicialJoinInr _ _ ≫ q = SSet.const x} {hlim : IsLimitDiagram q}
  {j : W ⟶ R} {hj : j.app (op ⦋0⦌) w = r} {c : S ⟶ R} {hc : c.app (op ⦋0⦌) k = r}

/-- If `j` is anodyne, then the map induced by `c` and `j` is unique. -/
theorem IsCotensorMap.eq (hjan : anodyneExtensions j)
    {m m' : HomotopyCategory.mk (cotensorEvaluation p hp w) ⟶
      HomotopyCategory.mk (cotensorEvaluation q hq k)}
    (hm : IsCotensorMap hp hplim hq hlim j hj c hc m)
    (hm' : IsCotensorMap hp hplim hq hlim j hj c hc m') : m = m' := by
  obtain ⟨g, hg, h⟩ := exists_cotensorClass_eq hp hplim
    (𝟙 (HomotopyCategory.mk (cotensorEvaluation p hp w)))
  have := hjan (terminal.from (sliceObjectMaps (cotensorEvaluation p hp w)))
    (HomotopicalAlgebra.mem_fibrations _)
  have sq : CommSq g j (terminal.from _) (terminal.from R) := ⟨terminal.hom_ext _ _⟩
  have hG : sq.lift.app (op ⦋0⦌) r = sliceObjectPoint _ := by
    rw [← hg, ← hj]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left (op ⦋0⦌)) w
  have h₁ := (hm sq.lift hG).trans (hm' sq.lift hG).symm
  simp only [sq.fac_left] at h₁
  rwa [h, Category.id_comp, Category.id_comp] at h₁

/-- If the cotensor `x ^ R` exists, then the map induced by `c` and `j` is compatible with the maps
from `x ^ R` induced by `j` and `c`. -/
theorem IsCotensorMap.cotensorMap_comp {m : HomotopyCategory.mk (cotensorEvaluation p hp w) ⟶
      HomotopyCategory.mk (cotensorEvaluation q hq k)}
    (hm : IsCotensorMap hp hplim hq hlim j hj c hc m)
    {s : simplicialJoin (Δ[0] : SSet.{u}) R ⟶ C} (hs : simplicialJoinInr _ _ ≫ s = SSet.const x)
    (hslim : IsLimitDiagram s) :
    cotensorMap hs hp hplim j hj ≫ m = cotensorMap hs hq hlim c hc := by
  obtain ⟨G, hG, h⟩ := exists_cotensorClass_eq hs hslim
    (𝟙 (HomotopyCategory.mk (cotensorEvaluation s hs r)))
  have h₁ := hm G hG
  rwa [← cotensorClass_comp_cotensorMap hs hslim hp hplim j hj G hG,
    ← cotensorClass_comp_cotensorMap hs hslim hq hlim c hc G hG, h, Category.id_comp,
    Category.id_comp] at h₁

/-- The map `cotensorMap u` is induced by the pointed map `u : S ⟶ W`. -/
theorem isCotensorMap_cotensorMap (hp : simplicialJoinInr _ _ ≫ p = SSet.const x)
    (hplim : IsLimitDiagram p) (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hlim : IsLimitDiagram q) (u : S ⟶ W) (hu : u.app (op ⦋0⦌) k = w) :
    IsCotensorMap hp hplim hq hlim (𝟙 W) rfl u hu (cotensorMap hp hq hlim u hu) := by
  intro d G hG
  rw [← cotensorClass_comp_cotensorMap hp hplim hq hlim u hu G hG]
  simp only [Category.id_comp]

end IsCotensorMap

/-! ### Cotensors with a wedge -/

section Wedge

variable {S₁ S₂ W : SSet.{u}} {k₁ : S₁ _⦋0⦌} {k₂ : S₂ _⦋0⦌} {w : W _⦋0⦌} {i₁ : S₁ ⟶ W} {i₂ : S₂ ⟶ W}
  {q₁ : simplicialJoin (Δ[0] : SSet.{u}) S₁ ⟶ C} {q₂ : simplicialJoin (Δ[0] : SSet.{u}) S₂ ⟶ C}
  {p : simplicialJoin (Δ[0] : SSet.{u}) W ⟶ C}

/-- Two maps to `x ^ (S₁ ∨ S₂)` are equal if their components are equal. -/
private theorem cotensorClass_wedge_ext
    (hW : IsPushout (SSet.const k₁ : (Δ[0] : SSet.{u}) ⟶ S₁) (SSet.const k₂) i₁ i₂)
    (h₁ : i₁.app (op ⦋0⦌) k₁ = w) (h₂ : i₂.app (op ⦋0⦌) k₂ = w)
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const x) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const x) (hlim₂ : IsLimitDiagram q₂)
    (hp : simplicialJoinInr _ _ ≫ p = SSet.const x) (hplim : IsLimitDiagram p)
    {Z : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory}
    (a b : Z ⟶ HomotopyCategory.mk (cotensorEvaluation p hp w))
    (hab₁ : a ≫ cotensorMap hp hq₁ hlim₁ i₁ h₁ = b ≫ cotensorMap hp hq₁ hlim₁ i₁ h₁)
    (hab₂ : a ≫ cotensorMap hp hq₂ hlim₂ i₂ h₂ = b ≫ cotensorMap hp hq₂ hlim₂ i₂ h₂) : a = b := by
  induction Z using HomotopyCategory.rec with | mk d => ?_
  obtain ⟨g, hg, rfl⟩ := exists_cotensorClass_eq hp hplim a
  obtain ⟨g', hg', rfl⟩ := exists_cotensorClass_eq hp hplim b
  rw [cotensorClass_comp_cotensorMap hp hplim, cotensorClass_comp_cotensorMap hp hplim]
    at hab₁ hab₂
  obtain ⟨G₁, hG₁, hs₁, ht₁⟩ := exists_family_of_evaluationClass_eq _ _ _
    ((cancel_mono _).1 hab₁)
  obtain ⟨G₂, hG₂, hs₂, ht₂⟩ := exists_family_of_evaluationClass_eq _ _ _
    ((cancel_mono _).1 hab₂)
  let G := hW.desc G₁ G₂ (by rw [SSet.const_comp, SSet.const_comp, hG₁, hG₂])
  have hG : G.app (op ⦋0⦌) w = sliceEdgePoint (Edge.id d) := by
    rw [← h₁, ← hG₁]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hW.inl_desc _ _ _) (op ⦋0⦌)) k₁
  have h := homMk_comp_evaluationClass (isFinal_coneSliceVertex hplim hp) (Edge.id d) hG
    (g := g') (g' := g)
    (hW.hom_ext (by rw [hW.inl_desc_assoc, ht₁]) (by rw [hW.inr_desc_assoc, ht₂]))
    (hW.hom_ext (by rw [hW.inl_desc_assoc, hs₁]) (by rw [hW.inr_desc_assoc, hs₂])) hg' hg
  rw [HomotopyCategory.homMk_id, Category.id_comp] at h
  rw [cotensorClass, cotensorClass, h]

/-- **The cotensor with a wedge.** Let `W` be the wedge of `S₁` and `S₂`, the pushout along the
vertices `k₁` and `k₂`. Then the inclusions `i₁` and `i₂` of `S₁` and `S₂` identify `x ^ W` with the
product of `x ^ S₁` and `x ^ S₂` in the homotopy category of the slice over `x`. -/
theorem isIso_lift_cotensorMap [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    (hW : IsPushout (SSet.const k₁ : (Δ[0] : SSet.{u}) ⟶ S₁) (SSet.const k₂) i₁ i₂)
    (h₁ : i₁.app (op ⦋0⦌) k₁ = w) (h₂ : i₂.app (op ⦋0⦌) k₂ = w)
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const x) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const x) (hlim₂ : IsLimitDiagram q₂)
    (hp : simplicialJoinInr _ _ ≫ p = SSet.const x) (hplim : IsLimitDiagram p) :
    IsIso (lift (cotensorMap hp hq₁ hlim₁ i₁ h₁) (cotensorMap hp hq₂ hlim₂ i₂ h₂)) := by
  let φ := lift (cotensorMap hp hq₁ hlim₁ i₁ h₁) (cotensorMap hp hq₂ hlim₂ i₂ h₂)
  have hφ {Z : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory}
      (z : Z ⟶ _) : ∃ a : Z ⟶ HomotopyCategory.mk (cotensorEvaluation p hp w), a ≫ φ = z := by
    induction Z using HomotopyCategory.rec with | mk d => ?_
    obtain ⟨g₁, hg₁, e₁⟩ := exists_cotensorClass_eq hq₁ hlim₁ (z ≫ fst _ _)
    obtain ⟨g₂, hg₂, e₂⟩ := exists_cotensorClass_eq hq₂ hlim₂ (z ≫ snd _ _)
    let g := hW.desc g₁ g₂ (by rw [SSet.const_comp, SSet.const_comp, hg₁, hg₂])
    have hg : g.app (op ⦋0⦌) w = sliceObjectPoint d := by
      rw [← h₁, ← hg₁]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hW.inl_desc _ _ _) (op ⦋0⦌)) k₁
    refine ⟨cotensorClass hp hplim g hg, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · rw [Category.assoc, lift_fst, cotensorClass_comp_cotensorMap hp hplim, ← e₁]
      simp only [g, hW.inl_desc]
    · rw [Category.assoc, lift_snd, cotensorClass_comp_cotensorMap hp hplim, ← e₂]
      simp only [g, hW.inr_desc]
  obtain ⟨ψ, hψ⟩ := hφ (𝟙 _)
  refine ⟨ψ, cotensorClass_wedge_ext hW h₁ h₂ hq₁ hlim₁ hq₂ hlim₂ hp hplim _ _ ?_ ?_, hψ⟩
  · have h : (φ ≫ ψ) ≫ φ = φ := by rw [Category.assoc, hψ, Category.comp_id]
    have h' := congrArg (· ≫ fst _ _) h
    simp only [φ, Category.assoc, lift_fst] at h'
    simpa only [φ, Category.assoc, Category.id_comp] using h'
  · have h : (φ ≫ ψ) ≫ φ = φ := by rw [Category.assoc, hψ, Category.comp_id]
    have h' := congrArg (· ≫ snd _ _) h
    simp only [φ, Category.assoc, lift_snd] at h'
    simpa only [φ, Category.assoc, Category.id_comp] using h'

end Wedge

end

end HigherToposTheory
