module

public import HigherToposTheory.Chapter6.EtaleGeometricMorphisms
public import HigherToposTheory.Chapter6.ProductInfinityTopos
import HigherToposTheory.Chapter2.FinalVertexSubcategory
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter5.ProductAdjunctions
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import HigherToposTheory.Chapter7.CoproductHomotopyDimension
import HigherToposTheory.Chapter7.InfinityToposConnectivity

/-!
# The projections of a product of ∞-topoi are étale

This is the first claim in step (a) of the proof of
[HTT Theorem 6.3.5.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=641).
Let `X = ∏ Xⱼ` be a product of ∞-topoi and `U` an object of `X` whose component `Uᵢ` is final and
whose other components are initial.

- `exists_sliceEquivalence_π`: the composite `X_{/U} ⟶ X ⟶ Xᵢ` is an equivalence. If `e` is a
  homotopy inverse, then `X ⟶ Xᵢ ≃ X_{/U}` is right adjoint to the projection `X_{/U} ⟶ X`.
- `isEtaleInverseImage_π` and `isEtale_productGeometricMorphism`: so the geometric morphism
  `Xᵢ ⟶ X` whose inverse image is the projection is étale.

For the equivalence, `X_{/U}` is the product of the slices `(Xⱼ)_{/Uⱼ}`
(`simplicialOvercategoryPiIso`). The factor `i` is `Xᵢ`. In every other factor all objects are
final, since initial objects of an ∞-topos are strict. For the adjunction, the left adjoint of the
projection `X ⟶ Xᵢ` puts an object of `Xᵢ` in place `i` and initial objects in the other places
(`isQuasicategoryLeftAdjoint_factorInclusion_π`).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (IsFinal IsInitial quasicategory_op)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Overcategories of a product -/

section Overcategories

variable {ι : Type u} {C : ι → SSet.{u}} {K : SSet.{u}}

/-- The overcategory of a diagram in a product is the product of the overcategories of the
components of the diagram. -/
def simplicialOvercategoryPiIso (p : K ⟶ ∏ᶜ C) :
    simplicialOvercategory p ≅ ∏ᶜ fun i ↦ simplicialOvercategory (p ≫ Pi.π C i) := by
  let π (i : ι) := simplicialOvercategoryPostcomp p (Pi.π C i)
  have ext {Z : SSet.{u}} (f g : Z ⟶ simplicialOvercategory p) (h : ∀ i, f ≫ π i = g ≫ π i) :
      f = g := by
    apply (simplicialOvercategoryHomEquiv p Z).injective
    refine Subtype.ext (Pi.hom_ext _ _ fun i ↦ ?_)
    rw [← simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryHomEquiv_postcomp]
    exact congrArg (fun a ↦ (simplicialOvercategoryHomEquiv (p ≫ Pi.π C i) Z a).val) (h i)
  let l : (∏ᶜ fun i ↦ simplicialOvercategory (p ≫ Pi.π C i)) ⟶ simplicialOvercategory p :=
    (simplicialOvercategoryHomEquiv p _).symm
      ⟨Pi.lift fun i ↦ (simplicialOvercategoryHomEquiv (p ≫ Pi.π C i) _
        (Pi.π (fun i ↦ simplicialOvercategory (p ≫ Pi.π C i)) i)).val, by
        refine Pi.hom_ext _ _ fun i ↦ ?_
        rw [Category.assoc, Pi.lift_comp_π]
        exact (simplicialOvercategoryHomEquiv (p ≫ Pi.π C i) _
          (Pi.π (fun i ↦ simplicialOvercategory (p ≫ Pi.π C i)) i)).property⟩
  have hl (i : ι) : l ≫ π i = Pi.π _ i := by
    apply (simplicialOvercategoryHomEquiv (p ≫ Pi.π C i) _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_postcomp, Equiv.apply_symm_apply, Pi.lift_comp_π]
  exact
    { hom := Pi.lift π
      inv := l
      hom_inv_id := ext _ _ fun i ↦ by
        rw [Category.assoc, hl, Pi.lift_comp_π, Category.id_comp]
      inv_hom_id := Pi.hom_ext _ _ fun i ↦ by
        rw [Category.assoc, Pi.lift_comp_π, hl, Category.id_comp] }

@[reassoc (attr := simp)]
theorem simplicialOvercategoryPiIso_hom_π (p : K ⟶ ∏ᶜ C) (i : ι) :
    (simplicialOvercategoryPiIso p).hom ≫ Pi.π _ i =
      simplicialOvercategoryPostcomp p (Pi.π C i) :=
  Pi.lift_comp_π _ _

end Overcategories

/-! ### Slices over initial objects -/

private theorem exists_homotopyInverse' {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {e : A ⟶ B} (he : categoricalEquivalences e) :
    ∃ e' : B ⟶ A, AreHomotopic (e ≫ e') (𝟙 A) ∧ AreHomotopic (e' ≫ e) (𝟙 B) := by
  obtain ⟨e', h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  exact ⟨e', (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂⟩

/-- Any two maps to an ∞-category all of whose objects are final are homotopic. -/
theorem areHomotopic_of_forall_isFinal {S K : SSet.{u}} [S.Quasicategory]
    (h : ∀ x : S _⦋0⦌, IsFinal S x) (f g : K ⟶ S) : AreHomotopic f g := by
  by_cases hS : Nonempty (S _⦋0⦌)
  · obtain ⟨s⟩ := hS
    have hTop : fullSubcategory S (stronglyFinal S) = ⊤ := by
      apply top_unique
      intro d x _
      exact (mem_fullSubcategory_obj _ _).2 fun v ↦ (stronglyFinal_iff_isFinal _).2 (h _)
    let e := Subcomplex.eqToIso hTop ≪≫ Subcomplex.topIso S
    have ht := (fullSubcategory_stronglyFinal_contractibleKan
      ⟨HomotopyCategory.mk s, (stronglyFinal_iff_isFinal _).2 (h s)⟩).2
    have ht' : trivialKanFibrations (terminal.from S) :=
      (trivialKanFibrations.arrow_mk_iso_iff (Arrow.isoMk e (Iso.refl _)
        (terminal.hom_ext _ _))).1 ht
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht'
    let P := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀.{u}
    obtain ⟨r, hr, -⟩ := exists_homotopyInverse' (categoricalEquivalences.comp_mem _ _
      (categoricalEquivalence_of_rlp_monomorphisms ht') (categoricalEquivalences.of_isIso P.hom))
    have key (f : K ⟶ S) : AreHomotopic (f ≫ (terminal.from S ≫ P.hom) ≫ r) f := by
      simpa only [Category.comp_id] using hr.comp_left f
    refine (key f).symm.trans (AreHomotopic.trans ?_ (key g))
    have h : f ≫ (terminal.from S ≫ P.hom) ≫ r = g ≫ (terminal.from S ≫ P.hom) ≫ r := by
      simp only [← Category.assoc]
      exact congrArg (· ≫ r) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [h]
    exact .refl _
  · have hK (n : SimplexCategoryᵒᵖ) (x : K.obj n) : False :=
      hS ⟨S.map (SimplexCategory.const ⦋0⦌ n.unop 0).op (f.app n x)⟩
    have : f = g := by
      ext n x
      exact (hK _ x).elim
    exact this ▸ .refl _

private theorem edgeMapEndpoints {X : SSet.{u}} {x y : X _⦋0⦌} (f : Edge x y) :
    let q : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm f.edge
    q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧
      q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
  dsimp only
  constructor
  · rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, f.src_eq]
  · rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 1),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, f.tgt_eq]

/-- An arrow between initial objects is an equivalence. -/
private theorem isIso_homMk_of_isInitial {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (hx : IsInitial C x) (hy : IsInitial C y) (e : Edge x y) : IsIso (homMk e) := by
  have hx' := (SimplicialMap.isHInitial_of_isInitial hx).isInitial_homotopyCategory.some
  have hy' := (SimplicialMap.isHInitial_of_isInitial hy).isInitial_homotopyCategory.some
  exact ⟨hy'.to _, hx'.hom_ext _ _, hy'.hom_ext _ _⟩

/-- **The slice over an initial object of an ∞-topos.** Initial objects are strict, so every object
of this slice is final. -/
theorem IsInfinityTopos.isFinal_overcategory_of_isInitial {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {z : X _⦋0⦌} (hz : IsInitial X z)
    (y : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
    IsFinal (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) y := by
  have := hX.quasicategory_ambient
  have := quasicategory_simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)
  obtain ⟨c, g, rfl⟩ := exists_overcategoryVertex_eq y
  have hU : HasUniversalColimitsOfShape (⊥_ SSet.{u + 1}) X := by
    have : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := by
      intro d
      have : IsEmpty ((⊥_ SSet.{u + 1}).obj d) :=
        ⟨fun x ↦ PEmpty.elim
          ((initial.to ((Functor.const _).obj (PEmpty : Type (u + 1)))).app d x)⟩
      infer_instance
    exact hX.hasSmallUniversalColimits _
  obtain ⟨hs, ht⟩ := edgeMapEndpoints g
  have hc : IsInitial X c :=
    hs ▸ isInitial_of_edge_to_isInitial hU (SSet.yonedaEquiv.symm g.edge) (ht.symm ▸ hz)
  rw [← isTruncatedObject_neg_two_iff_isFinal,
    ← isTruncatedMorphism_iff_isTruncatedObject_overcategory, isTruncatedMorphism_neg_two_iff_isIso]
  exact isIso_homMk_of_isInitial hc hz g

/-! ### The projections -/

section Projections

/-- **The left adjoint of a projection of a product.** For ∞-categories with initial objects `oⱼ`
the projection `∏ Xⱼ ⟶ Xᵢ` is right adjoint to the functor which puts an object of `Xᵢ` in place
`i` and the objects `oⱼ` in the other places. -/
theorem isQuasicategoryLeftAdjoint_factorInclusion_π {ι : Type u} {X : ι → SSet.{u}}
    (hX : ∀ j, (X j).Quasicategory) {o : ∀ j, X j _⦋0⦌} (ho : ∀ j, IsInitial (X j) (o j)) (i : ι) :
    IsQuasicategoryLeftAdjoint (factorInclusion o i) (Pi.π X i) := by
  have := hX i
  have := quasicategory_pi_of_factors hX
  have hop (j : ι) : (X j).op.Quasicategory := by have := hX j; exact quasicategory_op
  have : (∏ᶜ X).op.Quasicategory := quasicategory_op
  have h := isQuasicategoryLeftAdjoint_π hop (t := fun j ↦ SSet.opObjEquiv.symm (o j))
    (fun j ↦ (isInitial_iff_isFinal_op _).1 (ho j)) i
  have : (SSet.opFunctor.{u}).IsEquivalence :=
    inferInstanceAs SSet.opEquivalence.{u}.functor.IsEquivalence
  let e : (∏ᶜ X).op ≅ ∏ᶜ fun j ↦ (X j).op := PreservesProduct.iso SSet.opFunctor X
  have he (j : ι) : e.hom ≫ Pi.π (fun j ↦ (X j).op) j = SSet.opFunctor.map (Pi.π X j) := by
    dsimp only [e]
    rw [PreservesProduct.iso_hom]
    exact piComparison_comp_π SSet.opFunctor X j
  refine isQuasicategoryLeftAdjoint_of_op (h.of_endpointIso e (Iso.refl _) ?_ ?_)
  · exact (he i).trans (Category.comp_id _).symm
  · refine (Category.id_comp _).trans (Pi.hom_ext _ _ fun j ↦ ?_)
    rw [Category.assoc, he, ← Functor.map_comp]
    by_cases hj : i = j
    · subst hj
      rw [factorInclusion_π_self, factorInclusion_π_self]
      exact (SSet.opFunctor.map_id _).symm
    · rw [factorInclusion_π_of_ne _ hj, factorInclusion_π_of_ne _ hj]
      exact (LeanFormalizations.Quasicategories.op_const _).symm

variable {ι : Type (u + 1)} {X : ι → SSet.{u + 1}}

/-- **The projections of a product are étale, with an explicit object.** Let `X = ∏ Xⱼ` be a
product of ∞-topoi, and let `U` be an object of `X` with final component `Uᵢ` and initial
components `Uⱼ` for `j ≠ i`. The composite `X_{/U} ⟶ X ⟶ Xᵢ` is an equivalence of ∞-categories.
If `e` is a homotopy inverse of it, then `X ⟶ Xᵢ ≃ X_{/U}` is right adjoint to the projection
`X_{/U} ⟶ X`. -/
theorem exists_sliceEquivalence_π (hX : ∀ j, IsInfinityTopos.{u, u + 1} (X j)) (i : ι)
    {U : ∀ j, X j _⦋0⦌} (hi : IsFinal (X i) (U i)) (hU : ∀ j, i ≠ j → IsInitial (X j) (U j)) :
    let p : (Δ[0] : SSet.{u + 1}) ⟶ ∏ᶜ X := Pi.lift fun j ↦ SSet.const (U j)
    categoricalEquivalences (simplicialOvercategoryProjection p ≫ Pi.π X i) ∧
      ∃ e : X i ⟶ simplicialOvercategory p, categoricalEquivalences e ∧
        AreHomotopic (e ≫ simplicialOvercategoryProjection p ≫ Pi.π X i) (𝟙 _) ∧
          AreHomotopic ((simplicialOvercategoryProjection p ≫ Pi.π X i) ≫ e) (𝟙 _) ∧
            IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection p) (Pi.π X i ≫ e) := by
  intro p
  have hQ (j : ι) := (hX j).quasicategory_ambient
  have := quasicategory_pi_of_factors hQ
  have hp (j : ι) : p ≫ Pi.π X j = SSet.const (U j) := Pi.lift_comp_π _ _
  let S (j : ι) := simplicialOvercategory (p ≫ Pi.π X j)
  let q (j : ι) : S j ⟶ X j := simplicialOvercategoryProjection (p ≫ Pi.π X j)
  let c := simplicialOvercategoryPiIso p
  let r (j : ι) : simplicialOvercategory p ⟶ S j := simplicialOvercategoryPostcomp p (Pi.π X j)
  have hc (j : ι) : c.hom ≫ Pi.π S j = r j := simplicialOvercategoryPiIso_hom_π p j
  have hr (j : ι) : r j ≫ q j = simplicialOvercategoryProjection p ≫ Pi.π X j :=
    simplicialOvercategoryPostcomp_projection _ _
  have hS (j : ι) : (S j).Quasicategory := quasicategory_simplicialOvercategory _
  have : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  have hy (j : ι) : ∃ y : S j _⦋0⦌, (q j).app (op ⦋0⦌) y = U j := by
    have key (a : (Δ[0] : SSet.{u + 1}) ⟶ X j) (ha : a = SSet.const (U j)) :
        ∃ y : (simplicialOvercategory a) _⦋0⦌,
          (simplicialOvercategoryProjection a).app (op ⦋0⦌) y = U j := by
      subst ha
      exact ⟨_, simplicialOvercategoryProjection_overcategoryVertex (Edge.id (U j))⟩
    exact key _ (hp j)
  choose y hy using hy
  have hfin (j : ι) (hj : i ≠ j) (x : S j _⦋0⦌) : IsFinal (S j) x := by
    revert x
    dsimp only [S]
    rw [hp j]
    exact (hX j).isFinal_overcategory_of_isInitial (hU j hj)
  have hqi : categoricalEquivalences (q i) := by
    dsimp only [q, S]
    rw [hp i]
    have h := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 hi
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
    exact categoricalEquivalence_of_rlp_monomorphisms h
  -- Maps to the slice are determined up to homotopy by their component in place `i`.
  have hom {K : SSet.{u + 1}} {f g : K ⟶ simplicialOvercategory p}
      (h : AreHomotopic (f ≫ r i) (g ≫ r i)) : AreHomotopic f g := by
    have h' : AreHomotopic (f ≫ c.hom) (g ≫ c.hom) := (areHomotopic_pi_iff hS).2 fun j ↦ by
      by_cases hj : i = j
      · subst hj
        rwa [Category.assoc, Category.assoc, hc]
      · exact areHomotopic_of_forall_isFinal (hfin j hj) _ _
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h'.comp_right c.inv
  obtain ⟨s, hs₁, hs₂⟩ := exists_homotopyInverse' hqi
  let e : X i ⟶ simplicialOvercategory p := s ≫ factorInclusion y i ≫ c.inv
  have he : e ≫ r i = s := by
    rw [← hc]
    simp only [e, Category.assoc, Iso.inv_hom_id_assoc, factorInclusion_π_self, Category.comp_id]
  have h₁ : AreHomotopic (e ≫ simplicialOvercategoryProjection p ≫ Pi.π X i) (𝟙 _) := by
    rwa [← hr, ← Category.assoc, he]
  have h₂ : AreHomotopic ((simplicialOvercategoryProjection p ≫ Pi.π X i) ≫ e) (𝟙 _) := by
    refine hom ?_
    rw [Category.assoc, he, ← hr, Category.assoc, Category.id_comp]
    simpa only [Category.comp_id] using hs₁.comp_left (r i)
  have hinv (f : simplicialOvercategory p ⟶ X i) (g : X i ⟶ simplicialOvercategory p)
      (h : AreHomotopic (f ≫ g) (𝟙 _)) (h' : AreHomotopic (g ≫ f) (𝟙 _)) :
      categoricalEquivalences f ∧ categoricalEquivalences g :=
    ⟨(categoricalEquivalences_iff_exists_inverse f).2
      ⟨g, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h'⟩,
      (categoricalEquivalences_iff_exists_inverse g).2
        ⟨f, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h',
          (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h⟩⟩
  refine ⟨(hinv _ _ h₂ h₁).1, e, (hinv _ _ h₂ h₁).2, h₁, h₂, ?_⟩
  classical
  obtain ⟨z, hz⟩ := hasInitialObject_of_admitsSmallColimits (hX i).admitsSmallColimits
  let o := Function.update U i z
  have hoi (j : ι) (hj : i ≠ j) : o j = U j := Function.update_of_ne hj.symm _ _
  have ho (j : ι) : IsInitial (X j) (o j) := by
    by_cases hj : i = j
    · subst hj
      dsimp only [o]
      rwa [Function.update_self]
    · exact hoi j hj ▸ hU j hj
  refine (isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_areHomotopic_id
    h₂ h₁) (isQuasicategoryLeftAdjoint_factorInclusion_π hQ ho i)).of_areHomotopic_left ?_
  refine (areHomotopic_pi_iff hQ).2 fun j ↦ ?_
  by_cases hj : i = j
  · subst hj
    rw [Category.assoc, factorInclusion_π_self, Category.comp_id]
    exact .refl _
  · have h : (simplicialOvercategoryProjection p ≫ Pi.π X i) ≫ factorInclusion o i ≫ Pi.π X j =
        SSet.const (y j) ≫ q j := by
      rw [factorInclusion_π_of_ne _ hj, hoi j hj, SSet.comp_const, SSet.const_comp, hy j]
    rw [Category.assoc, h, ← hr j]
    exact (areHomotopic_of_forall_isFinal (hfin j hj) _ _).comp_right (q j)

/-- **The projections of a product of ∞-topoi are étale**, as inverse image functors. -/
theorem isEtaleInverseImage_π (hX : ∀ i, IsInfinityTopos.{u, u + 1} (X i)) (i : ι) :
    IsEtaleInverseImage (Pi.π X i) := by
  classical
  choose o ho using fun j ↦ hasInitialObject_of_admitsSmallColimits (hX j).admitsSmallColimits
  obtain ⟨t, ht⟩ := (hX i).connectivityAmbient.exists_isFinal
  obtain ⟨-, e, he, -, -, h⟩ := exists_sliceEquivalence_π hX i (U := Function.update o i t)
    (by rwa [Function.update_self]) fun j hj ↦ by
      rw [Function.update_of_ne hj.symm]; exact ho j
  exact ⟨_, e, he, h⟩

/-- The étale geometric morphisms `Xᵢ ⟶ ∏ Xⱼ` of a small family of ∞-topoi, with inverse image
the projection. -/
theorem isEtale_productGeometricMorphism [Small.{u} ι] (hX : ∀ i, IsInfinityTopos.{u, u + 1} (X i))
    {t : ∀ j, X j _⦋0⦌} (ht : ∀ j, IsFinal (X j) (t j)) (i : ι) :
    (productGeometricMorphism hX ht i).IsEtale :=
  isEtaleInverseImage_π hX i

end Projections

end

end HigherToposTheory
