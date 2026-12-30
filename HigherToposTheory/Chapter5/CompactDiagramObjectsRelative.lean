module

public import HigherToposTheory.Chapter5.CompactDiagramObjects
import HigherToposTheory.Chapter5.AdjointColimitPreservation
public import HigherToposTheory.Chapter5.CompactDiagramClosure
public import HigherToposTheory.Chapter5.AdjointCompactObjects
import all HigherToposTheory.Chapter5.AdjointCompactObjects
import all HigherToposTheory.Chapter5.DiagramCorepresentingCones
import HigherToposTheory.Chapter5.CompactObjectsInProducts
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Relative compactness in diagram quasicategories

[HTT Proposition 5.3.4.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=417)
with an independent bound on the degrees of the filtered indexing shapes.
The geometric comparisons act on each supplied cone and its original
restrictions, using the space-valued corepresentable comparison of HTT 5.4.5.7.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v shape

namespace HigherToposTheory

noncomputable section

/-- The original point-map presentation of the space-valued corepresentable. -/
abbrev corepresentingSpaces {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C) :
    (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ spaces.{u} :=
  printedCovariantYonedaRestriction (SSet.yonedaEquiv x)

/-- The lift of the original cone used by the space-valued test. -/
abbrev liftCorepresentingCone {K C : SSet.{u}} (c : simplicialRightCone K ⟶ C) :
    simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj C :=
  (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map c

/-- Both compactness tests use the same lifted cone and covariant Yoneda map. -/
theorem compactTestCone_eq_liftCorepresentingCone {K C : SSet.{u}}
    (x : (Δ[0] : SSet.{u}) ⟶ C) (c : simplicialRightCone K ⟶ C) :
    compactTestCone (SSet.yonedaEquiv x) c = liftCorepresentingCone c ≫ corepresentingSpaces x :=
  (Category.assoc _ _ _).symm

/-- The space-valued test computes the comparison over the original cone. -/
theorem isColimitDiagram_corepresentingSpaces_iff {K C : SSet.{u}} [C.Quasicategory]
    (x : (Δ[0] : SSet.{u}) ⟶ C) (c : simplicialRightCone K ⟶ C) :
    IsColimitDiagram (liftCorepresentingCone c ≫ corepresentingSpaces x) ↔
      simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  have hx : SSet.const (SSet.yonedaEquiv x) = x :=
    (SSet.yonedaEquiv_symm_zero _).symm.trans (SSet.yonedaEquiv.symm_apply_apply x)
  have h := compactTestCone_iff_geometric (SSet.yonedaEquiv x) c
  change IsColimitDiagram (compactTestCone (SSet.yonedaEquiv x) c) ↔
    simplicialGeometricWeakEquivalences
      (corepresentingConeComparison (SSet.const (SSet.yonedaEquiv x)) c).left at h
  rw [hx] at h
  exact (congrArg (fun d ↦ IsColimitDiagram d)
    (compactTestCone_eq_liftCorepresentingCone x c)).symm.to_iff.trans h

/-- At the given indexing bound, native compactness is equivalent to the
space-valued preservation test on every original small filtered colimit cone. -/
theorem isKappaCompactObject_iff_corepresentingSpaces {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u,v,shape} C κ) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    IsKappaCompactObject.{u,v,shape} κ (SSet.yonedaEquiv x) ↔
      ∀ {K : SSet.{u}} [FunctorToTypes.Small.{shape} K], IsKappaFiltered K κ →
        ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c →
          IsColimitDiagram (liftCorepresentingCone c ≫ corepresentingSpaces x) := by
  constructor
  · intro h K _ hK c hc
    exact (congrArg (fun d ↦ IsColimitDiagram d)
      (compactTestCone_eq_liftCorepresentingCone x c)).mp (h.2 hK c hc)
  · intro h
    refine ⟨hC, fun hK c hc ↦ ?_⟩
    exact (congrArg (fun d ↦ IsColimitDiagram d)
      (compactTestCone_eq_liftCorepresentingCone x c)).mpr (h hK c hc)

private abbrev PreservesCorepresentingSmallColimits {C : SSet.{u}}
    (x : (Δ[0] : SSet.{u}) ⟶ C) (κ : Cardinal.{v}) : Prop :=
  ∀ {K : SSet.{u}} [FunctorToTypes.Small.{shape} K], IsKappaFiltered K κ →
    ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c →
      IsColimitDiagram (liftCorepresentingCone c ≫ corepresentingSpaces x)

/-- Small filtered colimits assemble pointwise on the original functor quasicategory. -/
theorem HasSmallKappaFilteredColimits.diagramCategory {C : SSet.{u}}
    {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u,v,shape} C κ)
    (K : SSet.{u}) : HasSmallKappaFilteredColimits.{u,v,shape} ((ihom K).obj C) κ where
  quasicategory := by
    let := hC.quasicategory
    exact quasicategory_ihom K C
  isRegular := hC.isRegular
  exists_colimit hI p := by
    let := hC.quasicategory
    exact exists_colimitDiagram_functorSimplicialSet p (fun _ ↦ hC.exists_colimit hI _)

/-- Restriction preserves the supplied small filtered colimit cone. -/
theorem HasSmallKappaFilteredColimits.preserves_diagramRestriction {A B C : SSet.{u}}
    {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u,v,shape} C κ) (i : A ⟶ B) :
    IsSmallKappaContinuous.{u,v,shape} ((MonoidalClosed.pre i).app C) κ where
  domain := hC.diagramCategory B
  codomain := (hC.diagramCategory A).quasicategory
  preserves_colimit hI c hc := by
    let := hC.quasicategory
    exact isColimitDiagram_diagramRestriction i c hc (hC.exists_colimit hI)

/-- A categorical equivalence detects small compactness at the given point. -/
private theorem preservesCorepresentingSmallColimits_of_equivalence {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {κ : Cardinal.{v}} {e : C ⟶ D} (he : categoricalEquivalences e) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (hx : PreservesCorepresentingSmallColimits.{u, v, shape} (x ≫ e) κ) : PreservesCorepresentingSmallColimits.{u, v, shape} x κ := by
  intro I _ hI c hc
  let : I.Quasicategory := hI.1
  let : (simplicialRightCone I).Quasicategory :=
    quasicategory_simplicialJoin I (Δ[0] : SSet.{u})
  have h := (isColimitDiagram_corepresentingSpaces_iff _ _).1
    (hx hI _ ((isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hc))
  obtain ⟨J, _, _, i, hi⟩ := exists_cofinal_poset_for_corepresenting_comparison hI
  let r := simplicialRightConeFunctor.map i
  apply (isColimitDiagram_corepresentingSpaces_iff x c).2
  apply (geometric_corepresentingConeComparison_iff_cofinal_restriction hi x c).2
  have h' := (geometric_corepresentingConeComparison_iff_cofinal_restriction hi (x ≫ e) (c ≫ e)).1 h
  rw [← Category.assoc] at h'
  let : (simplicialRightCone (nerve J)).Quasicategory :=
    quasicategory_simplicialJoin (nerve J) (Δ[0] : SSet.{u})
  let m := corepresentingLeftFibrationMap e (x := x) (c := r ≫ c) rfl rfl
  exact (filteredFamilyComparison_iff_of_categoricalEquivalence m
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_corepresentingLeftFibration x (r ≫ c)))
    ((isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_corepresentingLeftFibration (x ≫ e) ((r ≫ c) ≫ e)))
    (categoricalEquivalences_corepresentingLeftFibrationMap he rfl rfl)).2 h'

variable {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}

private abbrev SmallDiagramCompactnessOn (C : SSet.{u}) (κ : Cardinal.{v}) (K : SSet.{u}) : Prop :=
  ∀ p : K ⟶ C, (∀ x : K _⦋0⦌,
    PreservesCorepresentingSmallColimits.{u, v, shape} (SSet.const x ≫ p) κ) →
      PreservesCorepresentingSmallColimits.{u, v, shape} (diagramPoint p) κ

omit [C.Quasicategory] in
private theorem compactnessOn_restrict {A B : SSet.{u}} (i : A ⟶ B)
    (hA : SmallDiagramCompactnessOn.{u, v, shape} C κ A) (p : B ⟶ C)
    (hp : ∀ x : B _⦋0⦌, PreservesCorepresentingSmallColimits.{u, v, shape} (SSet.const x ≫ p) κ) :
    PreservesCorepresentingSmallColimits.{u, v, shape} (diagramPoint p ≫ (MonoidalClosed.pre i).app C) κ := by
  rw [diagramPoint_pre]
  exact hA (i ≫ p) fun x ↦ by
    rw [← Category.assoc, SSet.const_comp]
    exact hp (i.app _ x)

private theorem compactnessOn_pushout
    (hC : HasSmallKappaFilteredColimits.{u, v, shape} C κ)
    {A B E X : SSet.{u}} {f : A ⟶ B} {g : A ⟶ E} {i : B ⟶ X} {j : E ⟶ X}
    (sq : IsPushout f g i j) (hg : Mono g)
    (hA : SmallDiagramCompactnessOn.{u, v, shape} C κ A)
    (hB : SmallDiagramCompactnessOn.{u, v, shape} C κ B)
    (hE : SmallDiagramCompactnessOn.{u, v, shape} C κ E) :
    SmallDiagramCompactnessOn.{u, v, shape} C κ X := by
  let : ((ihom X).obj C).Quasicategory := quasicategory_ihom X C
  let : ((ihom B).obj C).Quasicategory := quasicategory_ihom B C
  let : ((ihom E).obj C).Quasicategory := quasicategory_ihom E C
  let : ((ihom A).obj C).Quasicategory := quasicategory_ihom A C
  intro p hp L _ hL c hc
  let pb := (LeanFormalizations.Quasicategories.isPullback_pre_of_isPushout sq C).flip
  apply (isColimitDiagram_corepresentingSpaces_iff (diagramPoint p) c).2
  apply geometric_corepresenting_of_isPullback pb (categoricalFibrations_diagramRestriction g) hL
  · apply (isColimitDiagram_corepresentingSpaces_iff _ _).1
    exact compactnessOn_restrict j hE p hp hL _
      ((hC.preserves_diagramRestriction j).preserves_colimit hL c hc)
  · apply (isColimitDiagram_corepresentingSpaces_iff _ _).1
    exact compactnessOn_restrict i hB p hp hL _
      ((hC.preserves_diagramRestriction i).preserves_colimit hL c hc)
  · apply (isColimitDiagram_corepresentingSpaces_iff _ _).1
    have h : (MonoidalClosed.pre i).app C ≫ (MonoidalClosed.pre f).app C = (MonoidalClosed.pre (f ≫ i)).app C := by
      simp only [pre_map, NatTrans.comp_app]
    simp only [Category.assoc, h]
    exact compactnessOn_restrict (f ≫ i) hA p hp hL _
      ((hC.preserves_diagramRestriction (f ≫ i)).preserves_colimit hL c hc)

private theorem compactnessOn_of_categoricalEquivalence {A B : SSet.{u}} {i : A ⟶ B}
    (hi : categoricalEquivalences i) (hA : SmallDiagramCompactnessOn.{u, v, shape} C κ A) :
    SmallDiagramCompactnessOn.{u, v, shape} C κ B := by
  let : ((ihom A).obj C).Quasicategory := quasicategory_ihom A C
  let : ((ihom B).obj C).Quasicategory := quasicategory_ihom B C
  intro p hp
  exact preservesCorepresentingSmallColimits_of_equivalence ((SSet.categoricalEquivalences_iff_pre i).1 hi C)
    (diagramPoint p) (compactnessOn_restrict i hA p hp)

private theorem compactnessOn_point : SmallDiagramCompactnessOn.{u, v, shape} C κ Δ[0] := by
  let : ((ihom (Δ[0] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom Δ[0] C
  intro p hp
  let e : (ihom (Δ[0] : SSet.{u})).obj C ≅ C :=
    LeanFormalizations.Quasicategories.pointCotensorNatIso.app C
  apply preservesCorepresentingSmallColimits_of_equivalence (x := diagramPoint p) (e := e.hom)
    (categoricalEquivalences.of_isIso _)
  have h := diagramPoint_eval p (𝟙 (Δ[0] : SSet.{u}))
  rw [pre_id, NatTrans.id_app, Category.id_comp, Category.id_comp] at h
  change PreservesCorepresentingSmallColimits.{u, v, shape}
    (diagramPoint p ≫ LeanFormalizations.Quasicategories.pointCotensorNatIso.hom.app C) κ
  rw [h]
  let x := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  have hx : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hPoint : PreservesCorepresentingSmallColimits.{u, v, shape} (SSet.const x ≫ p) κ := hp x
  rw [hx, Category.id_comp] at hPoint
  exact @hPoint

private theorem compactnessOn_arrow (hC : HasSmallKappaFilteredColimits.{u, v, shape} C κ) :
    SmallDiagramCompactnessOn.{u, v, shape} C κ Δ[1] := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom _ C
  intro p hp L _ hL c hc
  let : L.Quasicategory := hL.1
  apply (isColimitDiagram_corepresentingSpaces_iff (diagramPoint p) c).2
  apply geometric_corepresentingArrow hL (diagramPoint p) c
  intro i j
  apply (isColimitDiagram_corepresentingSpaces_iff _ _).1
  rw [diagramPoint_arrowEndpoint_vertex]
  apply hp _ hL
  exact (isColimitDiagram_functorSimplicialSet_iff c (fun _ ↦ hC.exists_colimit hL _)).1 hc
    (stdSimplex.obj₀Equiv.symm j)

private theorem compactnessOn_simplex (hC : HasSmallKappaFilteredColimits.{u, v, shape} C κ)
    (n : ℕ) : SmallDiagramCompactnessOn.{u, v, shape} C κ Δ[n] := by
  exact diagramShape_induction_of_spine (SmallDiagramCompactnessOn.{u, v, shape} C κ)
    compactnessOn_of_categoricalEquivalence (compactnessOn_pushout hC)
    compactnessOn_point (compactnessOn_arrow hC) n

private theorem compactnessOn_coproduct {I : Type u} {K : I → SSet.{u}}
    (hC : HasSmallKappaFilteredColimits.{u,v,shape} C κ) (hI : HasCardinalLT I κ)
    (hK : ∀ i, SmallDiagramCompactnessOn.{u, v, shape} C κ (K i)) :
    SmallDiagramCompactnessOn.{u, v, shape} C κ (∐ K) := by
  let : ((ihom (∐ K)).obj C).Quasicategory := quasicategory_ihom _ C
  let : ∀ i, ((ihom (K i)).obj C).Quasicategory := fun i ↦ quasicategory_ihom _ C
  let : (∏ᶜ fun i ↦ (ihom (K i)).obj C).Quasicategory := quasicategory_pi_of_factors inferInstance
  let e := diagramCoproductIso (K := K) C
  let h := fun i ↦ hC.diagramCategory (K i)
  intro p hp
  apply preservesCorepresentingSmallColimits_of_equivalence (e := e.hom) (categoricalEquivalences.of_isIso _)
  apply (isKappaCompactObject_iff_corepresentingSpaces
    (hasSmallKappaFilteredColimits_pi hC.isRegular h) _).1
  apply isKappaCompactObject_pi_of_projections hC.isRegular hI h
  intro i
  rw [← SSet.yonedaEquiv_comp, Category.assoc, diagramCoproductIso_hom_π]
  exact (isKappaCompactObject_iff_corepresentingSpaces (h i) _).2
    (compactnessOn_restrict (Sigma.ι K i) (hK i) p hp)

private theorem compactnessOn_initial
    (hC : HasSmallKappaFilteredColimits.{u,v,shape} C κ) {A : SSet.{u}} (hA : IsInitial A) :
    SmallDiagramCompactnessOn.{u, v, shape} C κ A := by
  let K : PEmpty.{u + 1} → SSet.{u} := fun i ↦ i.elim
  have hInit : IsInitial (∐ K) := IsInitial.ofUniqueHom
    (fun Y : SSet.{u} ↦ Sigma.desc (f := K) (fun i ↦ i.elim : ∀ i, K i ⟶ Y))
    (fun Y m ↦ Sigma.hom_ext (f := K) _ _ (fun i ↦ i.elim))
  exact compactnessOn_of_categoricalEquivalence
    (categoricalEquivalences.of_isIso (hInit.uniqueUpToIso hA).hom)
    (compactnessOn_coproduct hC (hasCardinalLT_of_finite PEmpty.{u + 1} κ hC.isRegular.aleph0_le)
      (K := K) (fun i ↦ i.elim))

private theorem compactnessOn_tower
    (hC : HasSmallKappaFilteredColimits.{u, v, shape} C κ) (hκ : Cardinal.aleph0 < κ)
    (K : SSet.{u})
    (hStage : ∀ n, SmallDiagramCompactnessOn.{u, v, shape} C κ ((diagramSkeletons K).obj n)) :
    SmallDiagramCompactnessOn.{u, v, shape} C κ K := by
  let : ((ihom K).obj C).Quasicategory := quasicategory_ihom _ _
  intro p hp L _ hL c hc
  let : L.Quasicategory := hL.1
  apply (isColimitDiagram_corepresentingSpaces_iff (diagramPoint p) c).2
  apply geometric_corepresentingDiagramSkeleton hκ p hL c
  intro n
  let i := (relativeCellComplex K).incl.app n
  let : ((ihom ((diagramSkeletons K).obj n)).obj C).Quasicategory := quasicategory_ihom _ _
  apply (isColimitDiagram_corepresentingSpaces_iff _ _).1
  exact compactnessOn_restrict i (hStage n) p hp hL _
    ((hC.preserves_diagramRestriction i).preserves_colimit hL c hc)

/-- **HTT Proposition 5.3.4.13.** With small `κ`-filtered colimits, the original
diagram on a `κ`-small simplicial set is compact whenever its original vertex values
are compact. The indexing bound for the colimits and the cardinal universe are
independent of the ambient simplicial universe. -/
theorem isSmallKappaCompact_diagramPoint_of_vertexwise
    {C : SSet.{u}} {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u,v,shape} C κ)
    {K : SSet.{u}} (hK : LeanFormalizations.Quasicategories.IsKappaSmall K κ) (p : K ⟶ C)
    (hp : ∀ x : K _⦋0⦌, IsKappaCompactObject.{u,v,shape} κ (p.app (op ⦋0⦌) x)) :
    IsKappaCompactObject.{u,v,shape} κ (SSet.yonedaEquiv (functionSpaceDiagramPoint p)) := by
  let : C.Quasicategory := hC.quasicategory
  rw [← diagramPoint_eq_functionSpaceDiagramPoint]
  apply (isKappaCompactObject_iff_corepresentingSpaces (hC.diagramCategory K) _).2
  have h := diagramShape_induction_of_skeleton hC.isRegular.aleph0_le
    (SmallDiagramCompactnessOn.{u, v, shape} C κ)
    (fun e ↦ compactnessOn_of_categoricalEquivalence (categoricalEquivalences.of_isIso e.hom))
    (compactnessOn_initial hC) (compactnessOn_simplex hC)
    (fun hI F hF ↦ compactnessOn_coproduct hC (K := F) hI hF)
    (compactnessOn_pushout hC) (fun h K _ ↦ compactnessOn_tower hC h K) K hK
  apply @h p
  intro x
  apply (isKappaCompactObject_iff_corepresentingSpaces hC _).1
  simpa only [SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply] using hp x

/-- The common-universe case follows by restricting ambient colimit existence
to the same indexing universe. -/
theorem isKappaCompact_diagramPoint_of_vertexwise
    {C : SSet.{u}} {κ : Cardinal.{v}} (hC : HasKappaFilteredColimits C κ)
    {K : SSet.{u}} (hK : LeanFormalizations.Quasicategories.IsKappaSmall K κ) (p : K ⟶ C)
    (hp : ∀ x : K _⦋0⦌, IsKappaCompactObject.{u,v,u} κ (p.app (op ⦋0⦌) x)) :
    IsKappaCompactObject.{u,v,u} κ (SSet.yonedaEquiv (functionSpaceDiagramPoint p)) :=
  isSmallKappaCompact_diagramPoint_of_vertexwise hC.of_indexSize hK p hp

end
end HigherToposTheory
