module

public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
import all HigherToposTheory.Chapter2.UndercategoryFiberLimits
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.UndercategoryFiberPushoutHomotopy
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.ColimitSectionCriterion
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import all HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter6.ConstantConeShapes
import all HigherToposTheory.Chapter6.MapsToDiscreteObjects
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences

/-!
# A boundary test for precomposition on mapping spaces

Let `f : α ⟶ β` be a morphism and `w` an object of a quasicategory `D`. We give a test for the map
`Map(β, w) ⟶ Map(α, w)` to be an equivalence, in terms of extensions of single morphisms along
morphisms which lie over `f` (`isIso_nativePrecomposition_of_boundary`):

- every morphism `α ⟶ w` extends along `f`, and
- for every `n`, the same holds in the slice of `D` over the constant diagram `∂Δ[n + 1] ⟶ D` at
  `w`, for the morphisms over `f` and for the constant cone at `w` (`constantConeVertex`).

A morphism from an object `A` over `α` to the constant cone is a filling of the sphere in
`Map(α, w)` which `A` represents. So the second condition says that a sphere in `Map(β, w)` can be
filled if its image in `Map(α, w)` can be filled. No limits in `D` are used.

Conversely, if `Map(β, w) ⟶ Map(α, w)` is an equivalence, then morphisms `α ⟶ w` extend along `f`
(`exists_homMk_comp_eq_of_isIso_nativePrecomposition`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint HasSimplicialHomotopyInverse
  sectionSpaceRestriction hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rlp_monomorphisms_of_fibration_of_homotopyInverse exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.LocalEquivalences
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Precomposition and slices under an edge -/

variable {D : SSet.{u}} [D.Quasicategory]

/-- Precomposition with `f` on the mapping spaces into `w` is an equivalence exactly when the
restriction from the fibre over `w` of the slice under `f` to the fibre over `w` of the slice under
the source of `f` is a homotopy equivalence. -/
theorem isIso_nativePrecomposition_iff_undercategoryFiberRestrict (w : D _⦋0⦌)
    (f : (Δ[1] : SSet.{u}) ⟶ D) :
    IsIso (nativePrecomposition w f) ↔ HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberRestrict f (stdSimplex.δ (1 : Fin 2)) (SSet.const w)) := by
  rw [coneFiberRestriction_iff_representableSectionRestriction]
  have h := isIso_reverseEdgeTransport_iff_geometricRestriction _
    (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection
      (SSet.const w : (Δ[0] : SSet.{u}) ⟶ D)) f
  have hp := isRightFibration_simplicialOvercategoryProjection
    (SSet.const w : (Δ[0] : SSet.{u}) ⟶ D)
  have := kanComplex_sectionSpace_of_isRightFibration hp f
  have := kanComplex_sectionSpace_of_isRightFibration hp (stdSimplex.δ (1 : Fin 2) ≫ f)
  rw [hasSimplicialHomotopyInverse_iff_geometric]
  exact h.trans (geometric_sectionSpaceRestriction_iff_of_targetIso
    (simplicialOvercategoryIsoShared (SSet.const w : (Δ[0] : SSet.{u}) ⟶ D))
    (simplicialOvercategoryIsoShared_projection _) f (stdSimplex.δ (1 : Fin 2))).symm

/-! ### Constant cones -/

/-- A constant cone on a weakly contractible simplicial set is a limit cone. -/
theorem isLimitDiagram_const_of_isWeaklyContractible {K : SSet.{u}}
    (hK : IsWeaklyContractible K) (x : D _⦋0⦌) :
    IsLimitDiagram (SSet.const x : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ D) := by
  let : D.op.Quasicategory := quasicategory_op
  have he : oppositeLimitConeDiagram (SSet.const x : simplicialLeftCone K ⟶ D) =
      SSet.const (opObjEquiv.symm x) := by
    ext
    rfl
  have h : IsColimitDiagram (oppositeLimitConeDiagram (SSet.const x : simplicialLeftCone K ⟶ D)) :=
    he ▸ isColimitDiagram_const_of_isWeaklyContractible
      ((isWeaklyContractible_op_iff K).2 hK) (opObjEquiv.symm x)
  exact (isLimitDiagram_iff_isColimitDiagram_opposite (SSet.const x : simplicialLeftCone K ⟶ D)).2 h

/-- The constant cone at `w`, as an object of the slice over the constant diagram. -/
def constantConeVertex (K : SSet.{u}) (w : D _⦋0⦌) :
    (simplicialOvercategory (SSet.const w : K ⟶ D)) _⦋0⦌ :=
  (simplicialOvercategoryVertexEquiv (SSet.const w : K ⟶ D)).symm
    ⟨SSet.const w, SSet.comp_const _ _⟩

/-! ### Lifting edges along a right fibration with prescribed source -/

/-- Let `r : E ⟶ X` be a right fibration and let `a : A ⟶ z` be an edge of `E`. Suppose that `r(a)`
factors up to homotopy through an edge `e` out of `r(A)`. Then `e` lifts to an edge out of `A`. -/
theorem IsRightFibration.exists_lift_of_comp_eq {E X : SSet.{u}} [X.Quasicategory] {r : E ⟶ X}
    (hr : IsRightFibration r) {A z : E _⦋0⦌} (a : Edge A z) {b : X _⦋0⦌}
    (e : Edge (r.app (op ⦋0⦌) A) b)
    {v : HomotopyCategory.mk b ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) z)}
    (h : homMk e ≫ v = homMk (a.map r)) :
    ∃ e' : (Δ[1] : SSet.{u}) ⟶ E, stdSimplex.δ 1 ≫ e' = SSet.const A ∧
      e' ≫ r = SSet.yonedaEquiv.symm e.edge := by
  obtain ⟨v, rfl⟩ : ∃ e : Edge b (r.app (op ⦋0⦌) z), homMk e = v :=
    exists_edge_of_homotopyCategory_hom v
  obtain ⟨cs⟩ := compStruct_of_homMk_comp_eq h
  have hr' := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge r).1 hr
  obtain ⟨γ, hγ₀, hγ, -⟩ := hr'.1.2 (SSet.yonedaEquiv.symm v.edge) (SSet.const z) (by
    rw [Edge.δ_zero_yonedaEquiv_symm, SSet.const_comp, SSet.yonedaEquiv_symm_zero])
  obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := (hr'.2 γ).exists_triangle (SSet.yonedaEquiv.symm a.edge)
    (by rw [Edge.δ_zero_yonedaEquiv_symm, hγ₀, SSet.yonedaEquiv_symm_zero])
    (SSet.yonedaEquiv.symm cs.simplex)
    (by rw [Edge.CompStruct.δ_zero_yonedaEquiv_symm, hγ])
    (by rw [Edge.CompStruct.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]; rfl)
  refine ⟨stdSimplex.δ 2 ≫ σ, ?_, ?_⟩
  · rw [← Category.assoc, stdSimplex_δ_one_δ_two, Category.assoc, hσ₁,
      Edge.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · rw [Category.assoc, hσ, Edge.CompStruct.δ_two_yonedaEquiv_symm]

/-! ### The boundary test -/

private theorem extends_of_edge_eq {X : SSet.{u}} {x y x' y' z z' : X _⦋0⦌} {f : Edge x y}
    {f' : Edge x' y'} (hf : f.edge = f'.edge) (hz : z = z')
    (h : ∀ g : HomotopyCategory.mk x ⟶ HomotopyCategory.mk z, ∃ l, homMk f ≫ l = g)
    (g : HomotopyCategory.mk x' ⟶ HomotopyCategory.mk z') : ∃ l, homMk f' ≫ l = g := by
  obtain rfl : x = x' := by rw [← f.src_eq, hf, f'.src_eq]
  obtain rfl : y = y' := by rw [← f.tgt_eq, hf, f'.tgt_eq]
  obtain rfl : f = f' := Edge.ext hf
  subst hz
  exact h g

private theorem fiberHomEquiv_naturality {K C S T : SSet.{u}} (p : K ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) (i : S ⟶ T) (z : T ⟶ simplicialUndercategoryFiber p x) :
    (simplicialUndercategoryFiberHomEquiv p x S (i ≫ z)).val =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ i) ≫
        (simplicialUndercategoryFiberHomEquiv p x T z).val := by
  change (simplicialUndercategoryHomEquiv p S ((i ≫ z) ≫ _)).val = _
  rw [Category.assoc, simplicialUndercategoryHomEquiv_naturality]
  rfl

omit [D.Quasicategory] in
private theorem constantConeVertex_projection (K : SSet.{u}) (w : D _⦋0⦌) :
    (simplicialOvercategoryProjection _).app (op ⦋0⦌) (constantConeVertex K w) = w := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryProjection_homEquiv, constantConeVertex,
    ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply, SSet.comp_const,
    SSet.yonedaEquiv_symm_zero]

/-- **Boundary test.** Let `f : α ⟶ β` be a morphism and `w` an object. Suppose that every morphism
`α ⟶ w` extends along `f` up to homotopy. For every `n`, suppose also that in the slice over the
constant diagram `∂Δ[n + 1] ⟶ D` at `w` every morphism from `A` to the constant cone extends up to
homotopy along each morphism `A ⟶ B` which lies over `f`. Then precomposition with `f` is an
equivalence `Map(β, w) ⟶ Map(α, w)`. -/
theorem isIso_nativePrecomposition_of_boundary {w α β : D _⦋0⦌} (f : Edge α β)
    (h₀ : ∀ u : HomotopyCategory.mk α ⟶ HomotopyCategory.mk w, ∃ v, homMk f ≫ v = u)
    (h : ∀ (n : ℕ) {A B : (simplicialOvercategory
        (SSet.const w : (∂Δ[n + 1] : SSet.{u}) ⟶ D)) _⦋0⦌} (e : Edge A B),
      (e.map (simplicialOvercategoryProjection _)).edge = f.edge →
        ∀ u : HomotopyCategory.mk A ⟶ HomotopyCategory.mk (constantConeVertex _ w),
          ∃ v, homMk e ≫ v = u) :
    IsIso (nativePrecomposition w (SSet.yonedaEquiv.symm f.edge)) := by
  rw [isIso_nativePrecomposition_iff_undercategoryFiberRestrict]
  let F : (Δ[1] : SSet.{u}) ⟶ D := SSet.yonedaEquiv.symm f.edge
  let z : (Δ[0] : SSet.{u}) ⟶ D := SSet.const w
  have := kanComplex_simplicialUndercategoryFiber F z
  have := kanComplex_simplicialUndercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ F) z
  suffices (MorphismProperty.monomorphisms SSet.{u}).rlp (simplicialUndercategoryFiberRestrict F
      (stdSimplex.δ (1 : Fin 2)) z) from hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ this
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {t s} sq ↦ ?_⟩
  -- The two maps are cones on constant diagrams.
  let T := simplicialUndercategoryFiberHomEquiv F z _ t
  let S := simplicialUndercategoryFiberHomEquiv (stdSimplex.δ (1 : Fin 2) ≫ F) z _ s
  have hS : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫ S.val = SSet.const w :=
    S.property.2.trans (SSet.comp_const _ _)
  have hT : simplicialJoinInr (Δ[1] : SSet.{u}) (∂Δ[n] : SSet.{u}) ≫ T.val = SSet.const w :=
    T.property.2.trans (SSet.comp_const _ _)
  suffices ∃ G : simplicialJoin (Δ[1] : SSet.{u}) (Δ[n] : SSet.{u}) ⟶ D,
      simplicialJoinInl _ _ ≫ G = F ∧ simplicialJoinInr _ _ ≫ G = SSet.const w ∧
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ (SSet.boundary n).ι) ≫ G = T.val ∧
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫ G = S.val by
    obtain ⟨G, hG₁, hG₂, hG₃, hG₄⟩ := this
    let g := (simplicialUndercategoryFiberHomEquiv F z (Δ[n] : SSet.{u})).symm
      ⟨G, hG₁, hG₂.trans (SSet.comp_const _ _).symm⟩
    refine ⟨⟨g, ?_, ?_⟩⟩
    · apply (simplicialUndercategoryFiberHomEquiv F z _).injective
      apply Subtype.ext
      rw [fiberHomEquiv_naturality, Equiv.apply_symm_apply]
      exact hG₃
    · apply (simplicialUndercategoryFiberHomEquiv (stdSimplex.δ (1 : Fin 2) ≫ F) z _).injective
      apply Subtype.ext
      refine (simplicialUndercategoryFiberHomEquiv_restrict F (stdSimplex.δ (1 : Fin 2)) rfl z
        g).trans ?_
      rw [Equiv.apply_symm_apply]
      exact hG₄
  have hTS :
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (∂Δ[n] : SSet.{u})) ≫ T.val =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.boundary n).ι) ≫ S.val := by
    refine (simplicialUndercategoryFiberHomEquiv_restrict F (stdSimplex.δ (1 : Fin 2)) rfl z
      t).symm.trans ?_
    rw [← fiberHomEquiv_naturality]
    exact congrArg (fun k ↦ (simplicialUndercategoryFiberHomEquiv _ z _ k).val) sq.w
  -- Work in the slice over the constant diagram on the full simplex.
  let c' : (Δ[n] : SSet.{u}) ⟶ D := SSet.const w
  let A := (simplicialOvercategoryVertexEquiv c').symm ⟨S.val, hS⟩
  have hA : (simplicialOvercategoryProjection c').app (op ⦋0⦌) A = α := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryProjection_homEquiv,
      ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
    refine S.property.1.trans ?_
    rw [f.δ_one_yonedaEquiv_symm]
  let a : Edge A (constantConeVertex (Δ[n] : SSet.{u}) w) := by
    have h := (isFinal_coneVertex_of_eq (isLimitDiagram_const_of_isWeaklyContractible
      (isWeaklyContractible_stdSimplex ⦋n⦌) w) (SSet.comp_const _ _)).exists_hom A
    exact Edge.mk h.choose h.choose_spec.1 h.choose_spec.2
  suffices ∃ e' : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory c',
      stdSimplex.δ 1 ≫ e' = SSet.const A ∧ e' ≫ simplicialOvercategoryProjection c' = F ∧
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ (SSet.boundary n).ι) ≫
          (simplicialOvercategoryHomEquiv c' _ e').val = T.val by
    obtain ⟨e', h₁, h₂, h₃⟩ := this
    refine ⟨_, ?_, (simplicialOvercategoryHomEquiv c' _ e').property, h₃, ?_⟩
    · rw [← simplicialOvercategoryProjection_homEquiv, h₂]
    · rw [← simplicialOvercategoryHomEquiv_naturality, h₁, ← SSet.yonedaEquiv_symm_zero,
        ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
  cases n with
  | zero =>
    obtain ⟨v, hv⟩ := extends_of_edge_eq (f := f) (f' := f.ofEq hA.symm rfl) (z' :=
      (simplicialOvercategoryProjection c').app (op ⦋0⦌) (constantConeVertex (Δ[0] : SSet.{u}) w))
      rfl (constantConeVertex_projection _ w).symm h₀ (homMk (a.map _))
    obtain ⟨e', h₁, h₂⟩ :=
      (isRightFibration_simplicialOvercategoryProjection c').exists_lift_of_comp_eq
        a (f.ofEq hA.symm rfl) hv
    refine ⟨e', h₁, h₂, ?_⟩
    let e₀ : (⊥_ SSet.{u}) ≅ (∂Δ[0] : SSet.{u}) := initialIsInitial.uniqueUpToIso
      (Subcomplex.isInitialBot.ofIso (Subcomplex.eqToIso boundary_zero.symm))
    have : IsIso (simplicialJoinInl (Δ[1] : SSet.{u}) (∂Δ[0] : SSet.{u})) := by
      have h₁ :=
        LeanFormalizations.Quasicategories.isIso_simplicialJoinInl_initial (Δ[1] : SSet.{u})
      have h₂ : IsIso (simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ e₀.hom)) :=
        (simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[1] : SSet.{u})).prod e₀)).isIso_hom
      rw [← Category.id_comp (simplicialJoinInl (Δ[1] : SSet.{u}) (∂Δ[0] : SSet.{u})),
        ← simplicialJoinInl_naturality (𝟙 (Δ[1] : SSet.{u})) e₀.hom]
      exact IsIso.comp_isIso' h₁ h₂
    rw [← cancel_epi (simplicialJoinInl (Δ[1] : SSet.{u}) (∂Δ[0] : SSet.{u}))]
    refine Eq.trans ?_ T.property.1.symm
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
      ← simplicialOvercategoryProjection_homEquiv, h₂]
    rfl
  | succ n =>
    let c : (∂Δ[n + 1] : SSet.{u}) ⟶ D := SSet.const w
    have hc : (SSet.boundary (n + 1)).ι ≫ c' = c := SSet.comp_const _ _
    let : (simplicialOvercategory c).Quasicategory := quasicategory_simplicialOvercategory c
    let R := simplicialOvercategoryRestrict (SSet.boundary (n + 1)).ι hc
    let e : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory c :=
      (simplicialOvercategoryHomEquiv c _).symm ⟨T.val, hT⟩
    have he : e ≫ simplicialOvercategoryProjection c = F := by
      rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      exact T.property.1
    have hsrc : stdSimplex.δ 1 ≫ e = SSet.const (R.app (op ⦋0⦌) A) := by
      apply (simplicialOvercategoryHomEquiv c _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply,
        ← SSet.yonedaEquiv_symm_zero, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
        Equiv.apply_symm_apply]
      exact hTS
    let E : Edge (R.app (op ⦋0⦌) A) ((simplicialOvercategory c).δ 0 (SSet.yonedaEquiv e)) :=
      Edge.mk (SSet.yonedaEquiv e) (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, hsrc, SSet.yonedaEquiv_const]) rfl
    have hz : R.app (op ⦋0⦌) (constantConeVertex (Δ[n + 1] : SSet.{u}) w) =
        constantConeVertex (∂Δ[n + 1] : SSet.{u}) w := by
      apply (simplicialOvercategoryVertexEquiv c).injective
      apply Subtype.ext
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
        constantConeVertex, constantConeVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        SSet.comp_const]
    obtain ⟨v, hv⟩ := extends_of_edge_eq (f := E) (f' := E) rfl hz.symm
      (h n E (by
        rw [Edge.map_edge]
        refine (SSet.yonedaEquiv_comp e _).symm.trans ?_
        rw [he]
        exact Equiv.apply_symm_apply _ _)) (homMk (a.map R))
    obtain ⟨e', h₁, h₂⟩ := (isRightFibration_simplicialOvercategoryRestrict
      (SSet.boundary (n + 1)).ι hc).exists_lift_of_comp_eq a E hv
    have h₂' : e' ≫ R = e := h₂.trans (Equiv.symm_apply_apply _ _)
    refine ⟨e', h₁, ?_, ?_⟩
    · rw [← simplicialOvercategoryRestrict_projection (SSet.boundary (n + 1)).ι hc,
        ← Category.assoc, h₂', he]
    · rw [← simplicialOvercategoryHomEquiv_restrict _ hc, h₂', Equiv.apply_symm_apply]

/-- If precomposition with `f : α ⟶ β` is an equivalence `Map(β, w) ⟶ Map(α, w)`, then every
morphism `α ⟶ w` extends along `f` up to homotopy. -/
theorem exists_homMk_comp_eq_of_isIso_nativePrecomposition {w α β : D _⦋0⦌} (f : Edge α β)
    (h : IsIso (nativePrecomposition w (SSet.yonedaEquiv.symm f.edge)))
    (u : HomotopyCategory.mk α ⟶ HomotopyCategory.mk w) : ∃ v, homMk f ≫ v = u := by
  rw [isIso_nativePrecomposition_iff_undercategoryFiberRestrict] at h
  obtain ⟨u, rfl⟩ : ∃ e : Edge α w, homMk e = u := exists_edge_of_homotopyCategory_hom u
  let F : (Δ[1] : SSet.{u}) ⟶ D := SSet.yonedaEquiv.symm f.edge
  let z : (Δ[0] : SSet.{u}) ⟶ D := SSet.const w
  have := kanComplex_simplicialUndercategoryFiber F z
  have := fibration_simplicialUndercategoryFiberRestrict F (stdSimplex.δ (1 : Fin 2)) z
  obtain ⟨i, ⟨H⟩, ⟨K⟩⟩ := h
  have hrlp := rlp_monomorphisms_of_fibration_of_homotopyInverse _ i H K
  let A := overcategoryVertex u
  let S := simplicialOvercategoryVertexEquiv (SSet.const w : (Δ[0] : SSet.{u}) ⟶ D) A
  have hS : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ S.val =
      stdSimplex.δ (1 : Fin 2) ≫ F := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← simplicialOvercategoryProjection_homEquiv,
      SSet.yonedaEquiv_symm_comp, simplicialOvercategoryProjection_overcategoryVertex,
      f.δ_one_yonedaEquiv_symm]
  let s := (simplicialUndercategoryFiberHomEquiv (stdSimplex.δ (1 : Fin 2) ≫ F) z Δ[0]).symm
    ⟨S.val, hS, S.property.trans (SSet.comp_const _ _).symm⟩
  have := hrlp _ (MorphismProperty.monomorphisms.infer_property (initial.to (Δ[0] : SSet.{u})))
  have sq : CommSq (initial.to _) (initial.to (Δ[0] : SSet.{u}))
    (simplicialUndercategoryFiberRestrict F (stdSimplex.δ (1 : Fin 2)) z) s :=
      ⟨initial.hom_ext _ _⟩
  let T := simplicialUndercategoryFiberHomEquiv F z _ sq.lift
  have hT : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ T.val =
      S.val := by
    refine (simplicialUndercategoryFiberHomEquiv_restrict F (stdSimplex.δ (1 : Fin 2)) rfl z
      sq.lift).symm.trans ?_
    refine (congrArg (fun k ↦ (simplicialUndercategoryFiberHomEquiv _ z _ k).val)
      sq.fac_right).trans ?_
    rw [Equiv.apply_symm_apply]
  let E := (simplicialOvercategoryHomEquiv (SSet.const w : (Δ[0] : SSet.{u}) ⟶ D) Δ[1]).symm
    ⟨T.val, T.property.2.trans (SSet.comp_const _ _)⟩
  have hE : E ≫ simplicialOvercategoryProjection _ = F := by
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact T.property.1
  have hE₁ : (simplicialOvercategory _).δ 1 (SSet.yonedaEquiv E) = A := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← stdSimplex.yonedaEquiv_δ_comp,
      Equiv.symm_apply_apply, simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    exact hT
  let e : Edge A ((simplicialOvercategory _).δ 0 (SSet.yonedaEquiv E)) :=
    Edge.mk (SSet.yonedaEquiv E) hE₁ rfl
  have hev := overEdge_comp_homMk w e
  have hf : (e.map (simplicialOvercategoryProjection _)).edge = f.edge := by
    rw [Edge.map_edge]
    refine (SSet.yonedaEquiv_comp E _).symm.trans ?_
    rw [hE]
    exact Equiv.apply_symm_apply _ _
  have hβ : (simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{u}) ⟶ D)).app (op ⦋0⦌)
      ((simplicialOvercategory _).δ 0 (SSet.yonedaEquiv E)) = β := by
    rw [← (e.map (simplicialOvercategoryProjection _)).tgt_eq, hf, f.tgt_eq]
  refine ⟨homMk ((overVertexEdgeStruct w _).ofEq hβ rfl), ?_⟩
  exact homMk_triangle_congr hf rfl (overVertexEdgeStruct_overcategoryVertex u) hev

end

end HigherToposTheory
