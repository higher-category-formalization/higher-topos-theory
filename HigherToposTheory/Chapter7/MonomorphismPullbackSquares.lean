module

public import HigherToposTheory.Chapter7.PullbackSquareFibres
public import HigherToposTheory.Chapter5.TruncatedMorphisms

import all HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter5.IdempotentCompletionSlice
import HigherToposTheory.Chapter5.RightFibrationPresheaves
import HigherToposTheory.Chapter6.DisjointCoproductPullback
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import all HigherToposTheory.Chapter6.ArrowPullbacks

/-!
# Pullback squares with two parallel monomorphisms

Consider a square in an ∞-category `C` with vertices `x ⟶ b`, `x ⟶ a`, `a ⟶ c` and `b ⟶ c`, in
which the parallel morphisms `x ⟶ b` and `a ⟶ c` are monomorphisms, that is, `(-1)`-truncated.
Being a pullback is then a property which can be tested in the homotopy category: the square is a
pullback if and only if every `z ⟶ b` whose composite with `b ⟶ c` factors through `a` factors
through `x`.

The proof has two steps. Since `a ⟶ c` is a monomorphism, the restriction of the ∞-category of
cones on the cospan `a ⟶ c ⟵ b` to `C_{/b}` is fully faithful. So the cone given by the square is
a `(-1)`-truncated object, because `x ⟶ b` is one of `C_{/b}`. A `(-1)`-truncated object which
receives a morphism from every object is final.

## Main results

- `IsTruncatedObject.isFinal_of_forall_nonempty_edge`: a `(-1)`-truncated object which
  receives a morphism from every object is final.
- `IsSquareWithSides.isPullbackSquare_iff_of_isMonomorphism`: the criterion for pullback squares.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal cospanConeTriangle simplicialJoinStdIso
  exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

/-! ### Full faithfulness of the restriction to one corner -/

private theorem simplicialOvercategoryRestrict_comp {A B D : SSet.{u}} (i : A ⟶ B) (j : B ⟶ D)
    {p : D ⟶ C} {q : B ⟶ C} {r : A ⟶ C} (hj : j ≫ p = q) (hi : i ≫ q = r)
    (hij : (i ≫ j) ≫ p = r) :
    simplicialOvercategoryRestrict (i ≫ j) hij =
      simplicialOvercategoryRestrict j hj ≫ simplicialOvercategoryRestrict i hi := by
  apply (simplicialOvercategoryHomEquiv r _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_restrict, ← Category.id_comp (simplicialOvercategoryRestrict
    (i ≫ j) hij), simplicialOvercategoryHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryRestrict j hj),
    simplicialOvercategoryHomEquiv_restrict, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    prod_comp, Category.id_comp]

/-- If the leg `1 → 2` of a cospan `q` is a monomorphism, then a cone on `q` is determined by its
edge to the corner `0`: the restriction `C_{/q} ⟶ C_{/q(0)}` is fully faithful. -/
private theorem isFullyFaithful_restrict_corner [C.Quasicategory] (q : (Λ[2, 2] : SSet.{u}) ⟶ C)
    {a b c : C _⦋0⦌} {ac : Edge a c} (hac : IsMonomorphism ac)
    (h₁₂ : horn₂₂.ι₁₂ ≫ q = SSet.yonedaEquiv.symm ac.edge)
    (h₀ : (stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₀₂) ≫ q = SSet.const b) :
    SimplicialMap.IsFullyFaithful
      (simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₀₂) h₀) := by
  have hδ : Mono (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := inferInstance
  have hc : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm ac.edge = SSet.const c := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact ac.tgt_eq
  have hc' : stdSimplex.δ (0 : Fin 2) ≫ horn₂₂.ι₀₂ ≫ q = SSet.const c := by
    rw [← hc, ← h₁₂, ← Category.assoc, horn₂₂.isPushout.w, Category.assoc]
  have pb := isPullback_simplicialOvercategoryRestrict_of_isPushout horn₂₂.isPushout
    (p := q) rfl h₁₂ hc' hc
  have : InnerFibration (simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) hc') :=
    IsRightFibration.innerFibration (isRightFibration_simplicialOvercategoryRestrict _ hc')
  have := quasicategory_simplicialOvercategory (SSet.yonedaEquiv.symm ac.edge)
  have := quasicategory_simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)
  have := quasicategory_simplicialOvercategory (horn₂₂.ι₀₂ ≫ q)
  have := quasicategory_simplicialOvercategory q
  have hff := isFullyFaithful_pullback_fst_of_innerFibration
    (simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) hc')
    (simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) hc)
    ((isMonomorphism_iff_isFullyFaithful_overcategoryEdgeToTarget ac).1 hac)
  have h₀' : stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₀₂ ≫ q = SSet.const b := by
    rw [← h₀, Category.assoc]
  have hcat {X Y : SSet.{u}} {f : X ⟶ Y} (hf : categoricalEquivalences f) :
      SimplicialMap.IsFullyFaithful f :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hf)).1
  have htriv :=
    Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
    (stdSimplex.δ (1 : Fin 2))
    LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialEndpoint h₀'
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
  rw [simplicialOvercategoryRestrict_comp _ _ rfl h₀', ← pb.isoPullback_hom_fst, Category.assoc]
  exact (hcat (categoricalEquivalences.of_isIso _)).comp
    (hff.comp (hcat (categoricalEquivalence_of_rlp_monomorphisms htriv)))

private theorem corner_comp :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₀₂)) ≫ cospanConeProductIso.{u}.hom =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
  have h₁ : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn₂₂.ι₀₂.{u}) =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom ≫
        cospanConeTriangle horn₂₂.ι₀₂ :=
    ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom_inv_id_assoc _).symm
  have h₂ : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫
          stdSimplex.δ (2 : Fin 3) := by
    have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
      (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    rw [CategoryTheory.Functor.map_id] at h
    have e : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)) =
        SimplexCategory.δ (2 : Fin 3) := by
      ext i : 3
      fin_cases i <;> rfl
    exact h.trans (congrArg (_ ≫ ·) (congrArg stdSimplex.map e))
  have h₃ : (𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₀₂.{u})) =
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ (𝟙 _ ×ₘ horn₂₂.ι₀₂.{u}) := by
    rw [prod_comp, Category.comp_id]
  have h₄ : stdSimplex.δ (2 : Fin 3) ≫ squareTriangle.{u} 0 =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
    apply SSet.yonedaEquiv.injective
    apply prodStdSimplex.objEquiv.injective
    apply DFunLike.ext
    intro j
    fin_cases j <;> rfl
  calc
    _ = LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom ≫
          cospanConeTriangle horn₂₂.ι₀₂) ≫ cospanConeProductIso.{u}.hom := by
        rw [h₃, CategoryTheory.Functor.map_comp, Category.assoc]
        exact congrArg (fun t ↦ _ ≫ t ≫ _) h₁
    _ = LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom ≫
          squareTriangle.{u} 0 := by
        rw [Category.assoc, cospanConeProductIso_triangleZero]
    _ = _ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ squareTriangle.{u} 0) h₂).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₄)))

/-- The cone given by a square restricts at the corner `b` to the side `xb`. -/
private theorem restrict_corner_vertex {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (hs : IsSquareWithSides s xa xb ac bc) (q : (Λ[2, 2] : SSet.{u}) ⟶ C)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ cospanConeProductIso.hom ≫ s = q)
    (h₀ : (stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₀₂) ≫ q = SSet.const b) :
    (simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₀₂) h₀).app (op ⦋0⦌)
      ((simplicialOvercategoryVertexEquiv q).symm ⟨cospanConeProductIso.hom ≫ s, hq⟩) =
        overcategoryVertex xb := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,
    simplicialOvercategoryVertexEquiv_apply_val,
    ← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryHomEquiv_restrict,
    ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply, hs.top]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) corner_comp).trans
    (Category.assoc _ _ _))

/-! ### Final objects from truncated ones -/

/-- An object which is `(-1)`-truncated and receives a map from every object is final. -/
theorem IsTruncatedObject.isFinal_of_forall_nonempty_edge [C.Quasicategory] {c : C _⦋0⦌}
    (hc : IsTruncatedObject (-1) c) (h : ∀ d : C _⦋0⦌, Nonempty (Edge d c)) : IsFinal C c := by
  rw [← isTruncatedObject_neg_two_iff_isFinal]
  intro d
  have := rightMappingSpace_kanComplex d c
  have hK := hc d
  rw [isHomotopyTruncated_iff_exists_simplex_extension] at hK ⊢
  intro m _ f
  cases m with
  | zero =>
    obtain ⟨e⟩ := h d
    refine ⟨SSet.const ((rightMappingSpaceIso d c).inv.app (op ⦋0⦌)
      ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv d c).symm e)), ?_⟩
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨t, ht⟩
    obtain ⟨i, hi⟩ := (SSet.mem_boundary_iff_notMem_range t).1 ht
    exact (hi ⟨0, (Fin.eq_zero _).trans (Fin.eq_zero i).symm⟩).elim
  | succ m => exact hK (m + 1) (by omega) f

/-- A fully faithful functor reflects final objects among `(-1)`-truncated ones -/
private theorem isFinal_of_isFullyFaithful_of_isTruncatedObject {D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} (hf : SimplicialMap.IsFullyFaithful f) {c : C _⦋0⦌}
    (hc : IsTruncatedObject (-1) (f.app (op ⦋0⦌) c))
    (h : ∀ d : C _⦋0⦌, Nonempty (Edge (f.app (op ⦋0⦌) d) (f.app (op ⦋0⦌) c))) :
    IsFinal C c := by
  apply IsTruncatedObject.isFinal_of_forall_nonempty_edge
  · intro d
    have hm := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
      f).1 hf d c
    exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hm) (-1)).2 (hc (f.app (op ⦋0⦌) d))
  · intro d
    obtain ⟨e⟩ := h d
    obtain ⟨ff⟩ := hf.ordinary
    obtain ⟨e', -⟩ := exists_edge_of_homotopyCategory_hom
      (ff.preimage (X := HomotopyCategory.mk d) (Y := HomotopyCategory.mk c) (homMk e))
    exact ⟨e'⟩

/-- A square over a given cospan has two more sides. -/
private theorem exists_isSquareWithSides_of_cospan {t : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {a b c : C _⦋0⦌} {ac : Edge a c} {bc : Edge b c}
    (hac : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ t =
      SSet.yonedaEquiv.symm ac.edge)
    (hbc : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ t =
      SSet.yonedaEquiv.symm bc.edge) :
    ∃ (z : C _⦋0⦌) (za : Edge z a) (zb : Edge z b), IsSquareWithSides t za zb ac bc := by
  let l : (Δ[1] : SSet.{u}) ⟶ C := lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ t
  let m : (Δ[1] : SSet.{u}) ⟶ C := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ t
  have hl : stdSimplex.δ (0 : Fin 2) ≫ l = stdSimplex.δ (1 : Fin 2) ≫
      SSet.yonedaEquiv.symm ac.edge := by
    rw [← hac]
    simp only [l, ← Category.assoc]
    congr 1
    ext <;> simp [stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const]
  have hm : stdSimplex.δ (0 : Fin 2) ≫ m = stdSimplex.δ (1 : Fin 2) ≫
      SSet.yonedaEquiv.symm bc.edge := by
    rw [← hbc]
    simp only [m, ← Category.assoc]
    congr 1
    ext <;> simp [stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const]
  have hlm : stdSimplex.δ (1 : Fin 2) ≫ m = stdSimplex.δ (1 : Fin 2) ≫ l := by
    simp only [l, m, ← Category.assoc]
    congr 1
    ext <;> simp [stdSimplex.δ_one_eq_const]
  refine ⟨C.δ 1 (SSet.yonedaEquiv l), Edge.mk (SSet.yonedaEquiv l) rfl ?_,
    Edge.mk (SSet.yonedaEquiv m) ?_ ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hl, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, ac.src_eq]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hlm, stdSimplex.yonedaEquiv_δ_comp]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hm, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, bc.src_eq]
  · exact ⟨SSet.yonedaEquiv.symm_apply_apply _, SSet.yonedaEquiv.symm_apply_apply _,
      hac.symm, hbc.symm⟩

/-- **Pullback squares with two parallel monomorphisms.** Let `s` be a square of a quasicategory
with sides `xa : x ⟶ a`, `xb : x ⟶ b`, `ac : a ⟶ c` and `bc : b ⟶ c`, in which `xb` and `ac` are
monomorphisms. Then `s` is a pullback square if and only if every morphism `z ⟶ b` whose composite
with `bc` factors through `ac` in the homotopy category factors through `xb`. -/
theorem IsSquareWithSides.isPullbackSquare_iff_of_isMonomorphism [C.Quasicategory]
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b}
    {ac : Edge a c} {bc : Edge b c} (hs : IsSquareWithSides s xa xb ac bc)
    (hxb : IsMonomorphism xb) (hac : IsMonomorphism ac) :
    IsPullbackSquare s ↔ ∀ {z : C _⦋0⦌} (za : Edge z a) (zb : Edge z b),
      homMk za ≫ homMk ac = homMk zb ≫ homMk bc →
        ∃ k : Edge z x, homMk k ≫ homMk xb = homMk zb := by
  constructor
  · intro h z za zb hz
    obtain ⟨χ, -, hχ⟩ := h.exists_hom hs.left hs.top hs.bottom hs.right _ _ hz
    obtain ⟨k, rfl⟩ := exists_edge_of_homotopyCategory_hom χ
    exact ⟨k, hχ⟩
  · intro h
    rw [DisjointCoproductPullback.isPullbackSquare_iff_isLimitDiagram_cospan]
    let q : (Λ[2, 2] : SSet.{u}) ⟶ C :=
      simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ cospanConeProductIso.hom ≫ s
    have hq : productSquareCospan ≫ s = q := by
      rw [← productSquareCospan_eq, Category.assoc]; rfl
    have h₁₂ : horn₂₂.ι₁₂ ≫ q = SSet.yonedaEquiv.symm ac.edge := by
      rw [← hq, ← Category.assoc, productSquareCospan_second, hs.bottom]
    have h₀₂ : horn₂₂.ι₀₂ ≫ q = SSet.yonedaEquiv.symm bc.edge := by
      rw [← hq, ← Category.assoc, productSquareCospan_first, hs.right]
      rfl
    have h₀ : (stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₀₂) ≫ q = SSet.const b := by
      rw [Category.assoc, h₀₂]
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact bc.src_eq
    have := quasicategory_simplicialOvercategory q
    have := quasicategory_simplicialOvercategory (SSet.const b : (Δ[0] : SSet.{u}) ⟶ C)
    change IsFinal (simplicialOvercategory q) _
    refine isFinal_of_isFullyFaithful_of_isTruncatedObject
      (isFullyFaithful_restrict_corner q hac h₁₂ h₀) ?_ fun d ↦ ?_
    · rw [restrict_corner_vertex hs q rfl h₀]
      exact (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) xb).1 hxb
    · let w := simplicialOvercategoryVertexEquiv q d
      let t : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := cospanConeProductIso.inv ≫ w.val
      have ht : cospanConeProductIso.hom ≫ t = w.val := Iso.hom_inv_id_assoc _ _
      have htq : productSquareCospan ≫ t = q := by
        rw [← productSquareCospan_eq, Category.assoc, ht]
        exact w.property
      have h₁₂' : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ t =
          SSet.yonedaEquiv.symm ac.edge := by
        rw [← h₁₂, ← htq, ← Category.assoc, productSquareCospan_second]
      have h₀₂' : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ t =
          SSet.yonedaEquiv.symm bc.edge := by
        rw [← h₀₂, ← htq, ← Category.assoc, productSquareCospan_first]
        rfl
      obtain ⟨z, za, zb, htz⟩ := exists_isSquareWithSides_of_cospan h₁₂' h₀₂'
      obtain ⟨k, hk⟩ := h za zb htz.homMk_comp_eq
      obtain ⟨e, -⟩ := exists_edge_overcategoryVertex hk
      rw [restrict_corner_vertex hs q rfl h₀]
      have hd : d = (simplicialOvercategoryVertexEquiv q).symm
          ⟨cospanConeProductIso.hom ≫ t, htq⟩ := by
        apply (simplicialOvercategoryVertexEquiv q).injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext ht.symm
      rw [hd, restrict_corner_vertex htz q htq h₀]
      exact ⟨e⟩

end

end HigherToposTheory
