module

public import HigherToposTheory.Chapter6.DiagonalConnectivity
public import HigherToposTheory.Chapter6.ProductLimits
import HigherToposTheory.Chapter5.ProductColimits
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.LeftExactAt
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter7.HomotopyDimension

/-!
# Connectivity in products of ∞-categories

An edge of a product `∏ Xᵢ` of quasicategories is an effective epimorphism if and only if each of
its components is one. No exactness property of the factors is needed: Čech nerves are given by
finite limits, simplicial resolutions by colimits, and both are computed in each factor.

If the product and its factors have the exactness properties of ∞-topoi, then the same holds for
the vanishing of relative homotopy groups and for `n`-connective morphisms
([HTT Definition 6.5.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679)). By
`isFinal_pi_iff`, the case of a final target is the statement about `n`-connective objects.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {ι : Type u} {X : ι → SSet.{u}}

/-- Simplices of a product are determined by their components. -/
theorem pi_simplex_ext {n : ℕ} {x y : (∏ᶜ X) _⦋n⦌}
    (h : ∀ i, (Pi.π X i).app (op ⦋n⦌) x = (Pi.π X i).app (op ⦋n⦌) y) : x = y := by
  apply SSet.yonedaEquiv.symm.injective
  apply Pi.hom_ext
  intro i
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h i]

/-- A family of simplices of the factors is a simplex of the product. -/
theorem exists_pi_simplex {n : ℕ} (x : ∀ i, X i _⦋n⦌) :
    ∃ y : (∏ᶜ X) _⦋n⦌, ∀ i, (Pi.π X i).app (op ⦋n⦌) y = x i := by
  refine ⟨SSet.yonedaEquiv (Pi.lift fun i ↦ SSet.yonedaEquiv.symm (x i)), fun i ↦ ?_⟩
  rw [← SSet.yonedaEquiv_comp, Pi.lift_comp_π, Equiv.apply_symm_apply]

/-- A family of edges between the components of `a` and `b` is an edge from `a` to `b`. -/
theorem exists_pi_edge {a b : (∏ᶜ X) _⦋0⦌}
    (e : ∀ i, Edge ((Pi.π X i).app (op ⦋0⦌) a) ((Pi.π X i).app (op ⦋0⦌) b)) :
    ∃ f : Edge a b, ∀ i, (f.map (Pi.π X i)).edge = (e i).edge := by
  obtain ⟨f, hf⟩ := exists_pi_simplex fun i ↦ (e i).edge
  have hδ (k : Fin 2) (i : ι) : (Pi.π X i).app (op ⦋0⦌) ((∏ᶜ X).δ k f) = (X i).δ k (e i).edge := by
    rw [← hf i]
    exact ConcreteCategory.congr_hom ((Pi.π X i).naturality (SimplexCategory.δ k).op) f
  exact ⟨Edge.mk f (pi_simplex_ext fun i ↦ (hδ 1 i).trans (e i).src_eq)
    (pi_simplex_ext fun i ↦ (hδ 0 i).trans (e i).tgt_eq), hf⟩

open SimplicialObjectRestriction in
/-- Čech nerves in a product are computed in each factor. -/
theorem isCechNerve_pi_iff (hX : ∀ i, (X i).Quasicategory)
    (V : AugmentedSimplicialObjectIn (∏ᶜ X)) :
    IsCechNerve V ↔ ∀ i, IsCechNerve (V ≫ Pi.π X i) := by
  have := quasicategory_pi_of_factors hX
  have hforget (i : ι) :
      AugmentedSimplicialObjectIn.forget (V ≫ Pi.π X i) = V.forget ≫ Pi.π X i := by
    rw [AugmentedSimplicialObjectIn.forget_eq, AugmentedSimplicialObjectIn.forget_eq,
      Category.assoc]
  simp only [isCechNerve_iff, hforget, augmentationPullbackSquare_comp, IsGroupoidObject,
    faceSquareDiagram_comp, isLimitDiagram_pi_iff hX, forall_and]
  exact and_congr_left fun _ ↦ ⟨fun h i n S T s hST hs ↦ h n S T s hST hs i,
    fun h n S T s hST hs i ↦ h i n S T s hST hs⟩

/-- Simplicial resolutions in a product are computed in each factor. -/
theorem isSimplicialResolution_pi_iff (hX : ∀ i, (X i).Quasicategory)
    (V : AugmentedSimplicialObjectIn (∏ᶜ X)) :
    IsSimplicialResolution V ↔ ∀ i, IsSimplicialResolution (V ≫ Pi.π X i) := by
  have := quasicategory_pi_of_factors hX
  unfold IsSimplicialResolution
  simp only [augmentedSimplicialObjectConeEquiv_apply, ← Category.assoc]
  exact isColimitDiagram_pi_iff _

/-- **Effective epimorphisms in a product.** An edge of a product of quasicategories is an effective
epimorphism if and only if each component is one. -/
theorem isEffectiveEpimorphism_pi_iff (hX : ∀ i, (X i).Quasicategory) {a b : (∏ᶜ X) _⦋0⦌}
    (f : Edge a b) :
    IsEffectiveEpimorphism f ↔ ∀ i, IsEffectiveEpimorphism (f.map (Pi.π X i)) := by
  constructor
  · rintro ⟨V, ⟨hV, hf⟩, hres⟩ i
    exact ⟨V ≫ Pi.π X i, ⟨(isCechNerve_pi_iff hX V).1 hV i,
      congrArg ((Pi.π X i).app (op ⦋1⦌)) hf⟩, (isSimplicialResolution_pi_iff hX V).1 hres i⟩
  · intro h
    choose V hV hres using h
    let W : AugmentedSimplicialObjectIn (∏ᶜ X) := Pi.lift V
    have hW (i : ι) : W ≫ Pi.π X i = V i := Pi.lift_comp_π _ _
    refine ⟨W, ⟨(isCechNerve_pi_iff hX W).2 fun i ↦ (hW i).symm ▸ (hV i).1,
      pi_simplex_ext fun i ↦ ?_⟩, (isSimplicialResolution_pi_iff hX W).2 fun i ↦
        (hW i).symm ▸ hres i⟩
    exact (ConcreteCategory.congr_hom (congr_app (hW i) (op ⦋1⦌)) augmentationEdge).trans (hV i).2

/-- **Relative homotopy groups in a product.** For an object `v` of the slice over `y`, the homotopy
group in degree `n` is trivial if and only if this holds for each component of `v`, in the slice
over the component of `y`. -/
theorem hasTrivialHomotopyGroup_pi_iff (hP : ConnectivityAmbient (∏ᶜ X))
    (hX : ∀ i, ConnectivityAmbient (X i)) {y : (∏ᶜ X) _⦋0⦌}
    (v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ ∏ᶜ X)) _⦋0⦌) (n : ℕ) :
    HasTrivialHomotopyGroup v n ↔
      ∀ i, HasTrivialHomotopyGroup ((pointSliceMap (Pi.π X i) y).app (op ⦋0⦌) v) n := by
  have hQ (i : ι) := (hX i).quasicategory
  let := hP.quasicategory
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ ∏ᶜ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨q, hq, hlim⟩ := hP.exists_isLimitDiagram_overcategory y (∂Δ[n + 1] : SSet.{u})
    (SSet.const v)
  obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
  rw [hP.hasTrivialHomotopyGroup_iff h hlim, isEffectiveEpimorphism_pi_iff hQ]
  refine forall_congr' fun i ↦ ?_
  have hlim' := isLimitDiagram_comp_pointSliceMap (Pi.π X i) y hlim fun r hr ↦
    (isLimitDiagram_pi_iff hQ r).1 hr i
  rw [(hX i).hasTrivialHomotopyGroup_iff (h.comp (pointSliceMap (Pi.π X i) y)) hlim']
  let F := pointSliceMap (Pi.π X i) y
  have h₁ : ((h.apexEdge.map (simplicialOvercategoryProjection _)).map (Pi.π X i)).edge =
      ((h.apexEdge.map F).map (simplicialOvercategoryProjection _)).edge :=
    (ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection (Pi.π X i) y) (op ⦋1⦌))
      h.apexEdge.edge).symm
  have h₂ : ((h.apexEdge.map F).map (simplicialOvercategoryProjection _)).edge =
      ((h.comp F).apexEdge.map (simplicialOvercategoryProjection _)).edge :=
    congrArg ((simplicialOvercategoryProjection _).app (op ⦋1⦌)) (h.apexEdge_comp_edge F).symm
  have he := h₁.trans h₂
  exact isEffectiveEpimorphism_iff_of_areHomotopic (he ▸ AreHomotopic.refl _)

/-- **Connective morphisms in a product.** A morphism of the product is `n`-connective if and only
if each component is `n`-connective, for every `n` from `-1` to `∞`. -/
theorem isNConnective_pi_iff (hP : ConnectivityAmbient (∏ᶜ X))
    (hX : ∀ i, ConnectivityAmbient (X i)) {a b : (∏ᶜ X) _⦋0⦌} (f : Edge a b)
    (n : WithBot (WithTop ℕ)) :
    IsNConnective n f ↔ ∀ i, IsNConnective n (f.map (Pi.π X i)) := by
  cases n with
  | bot => exact ⟨fun _ _ ↦ isNConnective_bot _, fun _ ↦ isNConnective_bot _⟩
  | coe n =>
    simp only [isNConnective_coe_iff]
    rw [forall_and, isEffectiveEpimorphism_pi_iff fun i ↦ (hX i).quasicategory]
    refine and_congr_right fun _ ↦ ?_
    simp only [hasTrivialHomotopyGroup_pi_iff hP hX, pointSliceMap_overcategoryVertex]
    exact ⟨fun h i k hk ↦ h k hk i, fun h k hk i ↦ h i k hk⟩

end

end HigherToposTheory
