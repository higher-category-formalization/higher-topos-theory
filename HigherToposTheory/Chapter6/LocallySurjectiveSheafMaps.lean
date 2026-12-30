module

public import HigherToposTheory.Chapter6.SheavesOnDisjointFamilies
public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.YonedaPointClasses
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.CanonicalTopologies
import HigherToposTheory.Chapter6.CechNerveExistence
import HigherToposTheory.Chapter6.CechShiftedSquares
import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import HigherToposTheory.Chapter6.LeftExactAt
import HigherToposTheory.Chapter6.LocalizedOuterCones
import HigherToposTheory.Chapter6.UniversalColimitsClassification
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter6.CechMonomorphism
import all HigherToposTheory.Chapter6.InfinitySubobjects
import all HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
import all HigherToposTheory.Chapter6.SheavesOnDisjointFamilies
import all HigherToposTheory.Chapter6.TruncatedPresheafColimits

/-!
# Locally surjective maps of sheaves

[HTT, Lemma 6.2.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=616) (April 2017, printed
p. 598). Let `C` be a small ∞-category with a Grothendieck topology and `p : F' ⟶ F` a morphism of
sheaves on `C`. If every point of `F` lifts to `F'` after restriction to a covering sieve, then `p`
is an effective epimorphism in the ∞-category of sheaves.

## Main results

- `SiteSheaves.IsLocallySurjective J p`: every map `η : j(c) ⟶ F` has a covering sieve of `c` on
  which its restrictions lift along `p`, for a map `p` of presheaves. The largest such sieve is
  `SiteSheaves.liftingSieve p η`, see `SiteSheaves.isLocallySurjective_iff_liftingSieve_mem`.
- `SiteSheaves.isEffectiveEpimorphism_of_forall_family`: the lemma, with its hypothesis on `π₀ F(c)`
  and covering families as printed.
- `SiteSheaves.isEffectiveEpimorphism_of_isLocallySurjective`: the lemma for locally surjective `p`.
- `SiteSheaves.isLocallySurjective_iff_forall_π₀`: local surjectivity in terms of the restriction
  maps `π₀ F(c) ⟶ π₀ F(d)`.
- `SiteSheaves.IsLocallySurjective.isLocalEquivalence_of_isMonomorphism`: a locally surjective
  monomorphism of presheaves is inverted by all sheaves.
- `SiteSheaves.admitsFiniteColimits_op_sheavesOnSite` and
  `SiteSheaves.isLeftExact_sheavesOnSite_ι`: sheaves have finite limits, computed in presheaves.

## The hypothesis

HTT speaks of `η ∈ π₀ F(c)` and of the images of `η` and `η_α` in `π₀ F(c_α)`, for maps `c_α ⟶ c`
which generate a covering sieve. `SiteSheaves.isEffectiveEpimorphism_of_forall_family` states the
lemma in this form, with the restriction maps `presheaves.kanRestriction F g : F(c) ⟶ F(c_α)`.
`IsLocallySurjective` uses maps `η : j(c) ⟶ F` and a covering sieve instead, as the printed proof
does. The two forms are compared by the Yoneda lemma on path components
(`Chapter6/YonedaPointClasses`), see `SiteSheaves.isLocallySurjective_iff_forall_π₀` and
`SiteSheaves.IsLocallySurjective.of_forall_family`.

## Route

No sheafification functor is used, and its existence is not assumed. Sheaves are closed under limits
of presheaves (`Chapter5/LocalObjectLimits`), so `p` has a Čech nerve in sheaves, and this is also
its Čech nerve in presheaves. Let `I` be the colimit of its simplicial part in presheaves. Then
`I ⟶ F` is a monomorphism through which `p` factors, so it is locally surjective. (HTT replaces `F'`
by the image `I`; the printed text exchanges the names `F` and `F'` there.) It is a colimit of its
base changes along the maps `j(c) ⟶ F`, by universality of colimits. Each of these is a monomorphism
into `j(c)` which corresponds to a covering sieve, hence is inverted by all sheaves. So `F` is a
localization of `I`, and the augmented Čech nerve is a colimit diagram in sheaves
(`Chapter6/LocalizedOuterCones`).

Private declarations of the files under `import all` are used for pullback squares of monomorphisms,
for the sieve of a monomorphism into `j(c)` and for colimits of presheaves.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SiteSheaves

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

/-- The property of presheaves which defines `sheavesOnSite J`. -/
private abbrev IsSheafObj : ObjectProperty (presheaves C).HomotopyCategory := fun F ↦
  LocalEquivalences.IsLocal (coveringSubobjectMaps J) (HomotopyCategory.objEquiv F)

/-! ### Limits of sheaves -/

private theorem isStableUnderFiniteLimits_isSheafObj :
    IsStableUnderFiniteLimits (IsSheafObj J) := fun _ _ _ hq h ↦
  LocalEquivalences.isLocal_of_isLimitDiagram _ hq h

/-- **Sheaves have finite limits.** -/
theorem admitsFiniteColimits_op_sheavesOnSite :
    AdmitsFiniteColimits (sheavesOnSite J : SSet.{u + 1}).op :=
  (isStableUnderFiniteLimits_isSheafObj J).admitsFiniteColimits_op
    (admitsFiniteColimits_op_functorSpaces _)

/-- **Finite limits of sheaves are computed in presheaves.** -/
theorem isLeftExact_sheavesOnSite_ι : IsLeftExact (sheavesOnSite J).ι :=
  (isStableUnderFiniteLimits_isSheafObj J).isLeftExact_ι
    (admitsFiniteColimits_op_functorSpaces _)

/-! ### Local surjections -/

variable {J}

/-- The sieve of all `g : d ⟶ c` such that the restriction `j(d) ⟶ j(c) ⟶ F` of `η` along `g` lifts
along `p : F' ⟶ F`, in the homotopy category of presheaves. -/
@[expose] def liftingSieve {F' F : (presheaves C) _⦋0⦌} (p : (presheaves C).Edge F' F) {c : C _⦋0⦌}
    (η : (presheaves C).Edge (printedYonedaVertex c) F) : Sieve (HomotopyCategory.mk c) where
  arrows {y} h := ∃ e : C.Edge (HomotopyCategory.objEquiv y) c, homMk e = h ∧
    ∃ k : HomotopyCategory.mk (printedYonedaVertex (HomotopyCategory.objEquiv y)) ⟶
      HomotopyCategory.mk F', k ≫ homMk p = homMk (yonedaEdge e) ≫ homMk η
  downward_closed := by
    rintro y y' h ⟨e, rfl, k, hk⟩ g
    obtain ⟨a, rfl⟩ : ∃ a : C.Edge (HomotopyCategory.objEquiv y') (HomotopyCategory.objEquiv y),
      homMk a = g := exists_edge_of_homotopyCategory_hom g
    refine ⟨a.comp e, (HomotopyCategory.homMk_comp_homMk (a.compStruct e)).symm,
      homMk (yonedaEdge a) ≫ k, ?_⟩
    rw [Category.assoc, hk, ← Category.assoc]
    exact congrArg (· ≫ homMk η)
      (homMk_yonedaEdge_comp_iff.2 (HomotopyCategory.homMk_comp_homMk (a.compStruct e)))

/-- Membership in the lifting sieve, for an edge of `C`. -/
theorem liftingSieve_homMk_iff {F' F : (presheaves C) _⦋0⦌} (p : (presheaves C).Edge F' F)
    {c d : C _⦋0⦌} (η : (presheaves C).Edge (printedYonedaVertex c) F) (e : C.Edge d c) :
    (liftingSieve p η).arrows (homMk e) ↔
      ∃ k, k ≫ homMk p = homMk (yonedaEdge e) ≫ homMk η := by
  constructor
  · rintro ⟨e', he', k, hk⟩
    exact ⟨k, hk.trans (congrArg (· ≫ homMk η) (homMk_yonedaEdge_eq_iff.2 he'))⟩
  · rintro ⟨k, hk⟩
    exact ⟨e, rfl, k, hk⟩

/-- A map `p : F' ⟶ F` of presheaves is **locally surjective** for the topology `J` if every
`η : j(c) ⟶ F` has a covering sieve `R` of `c` such that the restriction of `η` along every `g` in
`R` lifts along `p`. By the Yoneda lemma `η` is a point of `F(c)`, up to homotopy. This is the
hypothesis of HTT Lemma 6.2.4.5. -/
@[expose] def IsLocallySurjective (J : InfinityGrothendieckTopology C) {F' F : (presheaves C) _⦋0⦌}
    (p : (presheaves C).Edge F' F) : Prop :=
  ∀ (c : C _⦋0⦌) (η : (presheaves C).Edge (printedYonedaVertex c) F),
    ∃ R : Sieve (HomotopyCategory.mk c), sieveEquivObjectSieve c R ∈ J.sieves c ∧
      ∀ (d : C _⦋0⦌) (g : C.Edge d c), R.arrows (homMk g) →
        ∃ k : HomotopyCategory.mk (printedYonedaVertex d) ⟶ HomotopyCategory.mk F',
          k ≫ homMk p = homMk (yonedaEdge g) ≫ homMk η

private theorem mem_sieves_of_le {c : C _⦋0⦌} {R S : Sieve (HomotopyCategory.mk c)}
    (hR : sieveEquivObjectSieve c R ∈ J.sieves c) (h : R ≤ S) :
    sieveEquivObjectSieve c S ∈ J.sieves c := by
  have hR' : R ∈ infinityGrothendieckTopologyEquivHomotopy C J (HomotopyCategory.mk c) := hR
  exact (infinityGrothendieckTopologyEquivHomotopy C J).superset_covering h hR'

/-- A map is locally surjective exactly when all of its lifting sieves are covering. -/
theorem isLocallySurjective_iff_liftingSieve_mem {F' F : (presheaves C) _⦋0⦌}
    {p : (presheaves C).Edge F' F} : IsLocallySurjective J p ↔
      ∀ (c : C _⦋0⦌) (η : (presheaves C).Edge (printedYonedaVertex c) F),
        sieveEquivObjectSieve c (liftingSieve p η) ∈ J.sieves c := by
  refine ⟨fun h c η ↦ ?_, fun h c η ↦ ⟨_, h c η, fun d g ↦ (liftingSieve_homMk_iff p η g).1⟩⟩
  obtain ⟨R, hR, hRp⟩ := h c η
  refine mem_sieves_of_le hR fun y g hg ↦ ?_
  obtain ⟨g', rfl⟩ : ∃ g' : C.Edge (HomotopyCategory.objEquiv y) c, homMk g' = g :=
    exists_edge_of_homotopyCategory_hom g
  exact ⟨g', rfl, hRp _ g' hg⟩

/-- **Local surjectivity on path components.** The hypothesis of HTT Lemma 6.2.4.5 for covering
sieves: a map `p : F' ⟶ F` is locally surjective exactly when every component `s` of `F(c)` has a
covering sieve of `c` such that the restriction of `s` along every `g : d ⟶ c` in this sieve is in
the image of `π₀ F'(d) ⟶ π₀ F(d)`. -/
theorem isLocallySurjective_iff_forall_π₀ {F' F : (presheaves C) _⦋0⦌}
    {p : (presheaves C).Edge F' F} : IsLocallySurjective J p ↔
      ∀ (c : C _⦋0⦌) (s : π₀ (presheaves.kanValue F c).obj),
        ∃ R : Sieve (HomotopyCategory.mk c), sieveEquivObjectSieve c R ∈ J.sieves c ∧
          ∀ (d : C _⦋0⦌) (g : C.Edge d c), R.arrows (homMk g) →
            mapπ₀ (presheaves.kanRestriction F g).hom s ∈
              Set.range (mapπ₀ (presheaves.kanValueMap p d).hom) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have key {c : C _⦋0⦌} (η : (presheaves C).Edge (printedYonedaVertex c) F) {d : C _⦋0⦌}
      (g : C.Edge d c) : (∃ k, k ≫ homMk p = homMk (yonedaEdge g) ≫ homMk η) ↔
        mapπ₀ (presheaves.kanRestriction F g).hom (presheaves.yonedaClass (homMk η)) ∈
          Set.range (mapπ₀ (presheaves.kanValueMap p d).hom) := by
    rw [presheaves.exists_comp_eq_iff_yonedaClass_mem_range,
      presheaves.yonedaClass_yonedaEdge_comp]
  constructor
  · intro h c s
    obtain ⟨φ, rfl⟩ := (presheaves.bijective_yonedaClass c F).2 s
    obtain ⟨η, rfl⟩ : ∃ η : (presheaves C).Edge (printedYonedaVertex c) F, homMk η = φ :=
      exists_edge_of_homotopyCategory_hom φ
    obtain ⟨R, hR, h⟩ := h c η
    exact ⟨R, hR, fun d g hg ↦ (key η g).1 (h d g hg)⟩
  · intro h c η
    obtain ⟨R, hR, h⟩ := h c (presheaves.yonedaClass (homMk η))
    exact ⟨R, hR, fun d g hg ↦ (key η g).2 (h d g hg)⟩

/-- **Local surjectivity for covering families.** If every component `s` of `F(c)` has a family of
maps `g i : x i ⟶ c` which generates a covering sieve, such that the restriction of `s` along every
`g i` is in the image of `π₀ F'(x i) ⟶ π₀ F(x i)`, then `p : F' ⟶ F` is locally surjective. -/
theorem IsLocallySurjective.of_forall_family {F' F : (presheaves C) _⦋0⦌}
    {p : (presheaves C).Edge F' F}
    (h : ∀ (c : C _⦋0⦌) (s : π₀ (presheaves.kanValue F c).obj),
      ∃ (A : Type u) (x : A → C _⦋0⦌) (g : ∀ i, C.Edge (x i) c),
        sieveEquivObjectSieve c (Sieve.ofArrows (fun i ↦ HomotopyCategory.mk (x i))
          fun i ↦ homMk (g i)) ∈ J.sieves c ∧
          ∀ i, mapπ₀ (presheaves.kanRestriction F (g i)).hom s ∈
            Set.range (mapπ₀ (presheaves.kanValueMap p (x i)).hom)) :
    IsLocallySurjective J p := by
  refine isLocallySurjective_iff_liftingSieve_mem.2 fun c η ↦ ?_
  obtain ⟨A, x, g, hcov, hg⟩ := h c (presheaves.yonedaClass (homMk η))
  refine mem_sieves_of_le hcov ?_
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  refine (liftingSieve_homMk_iff p η (g i)).2 ?_
  rw [presheaves.exists_comp_eq_iff_yonedaClass_mem_range, presheaves.yonedaClass_yonedaEdge_comp]
  exact hg i

/-- The pullback along `j(c) ⟶ F` of a locally surjective monomorphism corresponds to a covering
sieve. -/
private theorem mem_coveringSubobjectMaps_of_isMonoPullbackSquare {F' F : (presheaves C) _⦋0⦌}
    {p : (presheaves C).Edge F' F} (hp : IsLocallySurjective J p) (hm : IsMonomorphism p)
    {c : C _⦋0⦌} {x : (presheaves C) _⦋0⦌} (hx : x = printedYonedaVertex c)
    {η : (presheaves C).Edge x F}
    {G : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (presheaves C)}
    (hG : IsMonoPullbackSquare G η p) :
    SSet.yonedaEquiv.symm (pullbackEdge hG).edge ∈ coveringSubobjectMaps J := by
  subst hx
  obtain ⟨R, hR, h⟩ := hp c η
  refine ⟨?_, c, _, mem_sieves_of_le hR fun y g hg ↦ ?_,
    correspondsToSieve_factorizationSieve (pullbackEdge hG)⟩
  · exact (isMonomorphism_congr (e := pullbackEdge hG) (Equiv.apply_symm_apply _ _).symm).1
      (isMonomorphism_pullbackEdge hG hm)
  · obtain ⟨g', rfl⟩ : ∃ g' : C.Edge (HomotopyCategory.objEquiv y) c, homMk g' = g :=
      exists_edge_of_homotopyCategory_hom g
    obtain ⟨k, hk⟩ := h _ g' hg
    exact (factorizationSieve_homMk_iff _ g').2 (exists_lift_of_isPullbackSquare hG _ k hk)

private theorem edgeOfArrowVertex_eq_arrowVertexEquiv {D : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj D) _⦋0⦌) :
    edgeOfArrowVertex v = arrowVertexEquiv D v := by
  apply SSet.hom_ext
  intro n
  rfl

private theorem isColimitDiagram_of_arrowEndpoints {K D : SSet.{u}} [D.Quasicategory]
    (q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj D)
    (h : ∀ i, IsColimitDiagram (q ≫ arrowEndpoint D i)) : IsColimitDiagram q := by
  have he (s : (Δ[1] : SSet.{u}) _⦋0⦌) : IsColimitDiagram (q ≫ evalAtVertex s D) := by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    exact h i
  exact (isColimitDiagram_functorSimplicialSet_iff q
    fun s ↦ ⟨_, (Category.assoc _ _ _).symm, he s⟩).2 he

/-- **A locally surjective monomorphism of presheaves is a local equivalence.** It is a colimit of
its base changes along the maps `j(c) ⟶ F`, which correspond to covering sieves. -/
theorem IsLocallySurjective.isLocalEquivalence_of_isMonomorphism {F' F : (presheaves C) _⦋0⦌}
    {p : (presheaves C).Edge F' F} (hp : IsLocallySurjective J p) (hm : IsMonomorphism p) :
    LocalEquivalences.IsLocalEquivalence (coveringSubobjectMaps J)
      (SSet.yonedaEquiv.symm p.edge) := by
  let K := printedYonedaDensityIndex C F
  let t : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ presheaves C := printedYonedaDensityCone C F
  have hK : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall C F
  have ht : IsColimitDiagram t := isColimitDiagram_printedYonedaDensityCone C F
  have hta : simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ t = SSet.const F :=
    printedYonedaDensityCone_apex C F
  let v := (arrowVertexEquiv (presheaves C)).symm (SSet.yonedaEquiv.symm p.edge)
  obtain ⟨β, hβ, hβt, hβa, hβs⟩ := exists_isCartesianTransformation_isColimitDiagram
    (presheaves_universal K) (fun d ↦ presheaves_exists_colimit d) ht (SSet.const v) (by
      rw [arrowEndpoint_of_point, SSet.yonedaEquiv_const, Equiv.apply_symm_apply,
        edgeEndpointPoint_one, SSet.Edge.δ_zero_yonedaEquiv_symm, hta,
        SSet.yonedaEquiv_symm_zero])
  have hβc : IsColimitDiagram β := isColimitDiagram_of_arrowEndpoints β fun i ↦ by
    fin_cases i
    · exact hβs
    · exact hβt ▸ ht
  have hS := LocalEquivalences.isStronglySaturated_isLocalEquivalence.{u + 1, u}
    (C := presheaves C) (fun K _ q ↦ exists_colimitDiagram_functorSpaces q)
    (coveringSubobjectMaps J)
  have key := hS.colimit hK hβc fun x ↦ ?_
  · have hv : β.app (op ⦋0⦌) (simplicialRightConeVertex K) = v := by
      have h : simplicialRightConePoint.app K ≫ β = SSet.const v := hβa
      have h' := congrArg SSet.yonedaEquiv h
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp] at h'
      exact h'
    have h := (congrArg (fun w ↦ LocalEquivalences.IsLocalEquivalence (coveringSubobjectMaps J)
      (edgeOfArrowVertex w)) hv).mp key
    rwa [edgeOfArrowVertex_eq_arrowVertexEquiv, Equiv.apply_symm_apply] at h
  · have hG : IsMonoPullbackSquare (joinConeLegMap x ≫ β) ((joinConeLeg t x).ofEq rfl
        ((congrArg SSet.yonedaEquiv hta).trans (SSet.yonedaEquiv_const _))) p := by
      refine ⟨(isCartesianTransformation_iff_cartesianEdges β).1 hβ _, ?_, ?_⟩
      · rw [Category.assoc, hβt]
        exact (yonedaEquiv_symm_joinConeLeg_edge t x).symm
      · rw [← Category.assoc, CechTruncation.δ_zero_comp_joinEdge, hβa, SSet.yonedaEquiv_const,
          Equiv.apply_symm_apply]
    have hx : (simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ t).app (op ⦋0⦌) x =
        printedYonedaVertex (printedYonedaDensityVertex x) :=
      (congrArg (fun m ↦ (ConcreteCategory.hom (m.app (op ⦋0⦌))) x)
        (printedYonedaDensityCone_diagram C F)).trans rfl
    have hmem := mem_coveringSubobjectMaps_of_isMonoPullbackSquare hp hm hx hG
    have hedge : edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ β).app (op ⦋0⦌) x) =
        SSet.yonedaEquiv.symm (pullbackEdge hG).edge := by
      rw [pullbackEdge_edge, Equiv.symm_apply_apply, edgeOfArrowVertex_eq_arrowVertexEquiv,
        ← Category.assoc, CechTruncation.δ_one_comp_joinEdge, Category.assoc,
        SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      rfl
    rw [hedge]
    exact fun z hz ↦ hz _ hmem

/-- **HTT Lemma 6.2.4.5.** Let `C` be a small ∞-category with a Grothendieck topology `J` and
`p : F' ⟶ F` a morphism of sheaves on `C`. If `p` is locally surjective, then it is an effective
epimorphism in the ∞-category of sheaves. -/
theorem isEffectiveEpimorphism_of_isLocallySurjective {F' F : (sheavesOnSite J : SSet.{u + 1}) _⦋0⦌}
    (p : (sheavesOnSite J : SSet.{u + 1}).Edge F' F)
    (hp : IsLocallySurjective J (p.map (sheavesOnSite J).ι)) : IsEffectiveEpimorphism p := by
  let P := IsSheafObj J
  let ι := (sheavesOnSite J).ι
  let : (sheavesOnSite J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let Dop := (simplexCategoryNerve.{u + 1}).op
  have : FunctorToTypes.Small.{u} Dop := small_simplexCategoryNerve_op.{u}
  obtain ⟨V, hV⟩ := exists_isCechNerveOf_of_hasPullbacks
    (isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op
      (admitsFiniteColimits_op_sheavesOnSite J)) p
  have hle := isLeftExact_sheavesOnSite_ι J
  have hW : IsCechNerveOf (V ≫ ι) (p.map ι) := ⟨isCechNerve_comp_of_isLeftExactAt hV.1
    (hle.isLeftExactAt _) (hle.isLeftExactAt _), congrArg (ι.app (op ⦋1⦌)) hV.2⟩
  let N := augmentedSimplicialObjectConeEquiv (presheaves C) (V ≫ ι)
  have hN : N = augmentedSimplicialObjectConeEquiv _ V ≫ ι := by
    dsimp only [N]
    rw [augmentedSimplicialObjectConeEquiv_apply, augmentedSimplicialObjectConeEquiv_apply,
      Category.assoc]
  obtain ⟨ψ, hψN, hψ⟩ : ∃ ψ : simplicialJoin Dop (Δ[0] : SSet.{u + 1}) ⟶ presheaves C,
      simplicialJoinInl _ _ ≫ ψ = simplicialJoinInl _ _ ≫ N ∧ IsColimitDiagram ψ :=
    exists_colimitDiagram_functorSpaces (K := Dop) _
  obtain ⟨Φ, hΦin, hΦout⟩ := CechTruncation.exists_of_isColimitDiagram hψ N hψN.symm
  have hΦ : IsColimitDiagram (simplicialJoinInl _ Δ[0] ≫ Φ) := hΦin ▸ hψ
  obtain ⟨htr, hiff⟩ := CechTruncation.isTruncation_of_isCechNerveOf
    (C := presheaves C) (presheaves_universal Dop)
    (fun d ↦ presheaves_exists_colimit d) hW hΦ hΦout
  obtain ⟨hd, hbase⟩ := CechTruncation.base_degreeVertex_zero_eq_overcategoryVertex_of_isCechNerveOf
    (C := presheaves C) hW hΦout
  let p₀ := (CechTruncation.apexEdgeToTarget Φ).ofEq rfl hd.symm
  have hp₀ : IsMonomorphism p₀ :=
    (isMonomorphism_congr (e := SSet.Edge.mk' (SSet.yonedaEquiv (CechTruncation.apexEdge Φ)))
      (e' := p₀) rfl).1 ((CechTruncation.isTruncatedObject_apex_iff Φ).1 htr)
  obtain ⟨i, hi⟩ : ∃ i, i ≫ homMk p₀ = homMk (p.map ι) := by
    obtain ⟨e⟩ := (hiff htr).1 ⟨SSet.Edge.id _⟩
    rw [hbase, CechTruncation.apex_eq_overcategoryVertex] at e
    obtain ⟨i, hi⟩ := exists_comp_eq_of_edge_overcategoryVertex e
    rw [homMk_ofEq] at hi
    refine ⟨i, ?_⟩
    dsimp only [p₀]
    rw [homMk_ofEq, ← Category.assoc, hi, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  have hloc : IsLocallySurjective J p₀ := fun c η ↦ by
    obtain ⟨R, hR, h⟩ := hp c η
    refine ⟨R, hR, fun d g hg ↦ ?_⟩
    obtain ⟨k, hk⟩ := h d g hg
    exact ⟨k ≫ i, by rw [Category.assoc, hi, hk]⟩
  have he := hloc.isLocalEquivalence_of_isMonomorphism hp₀
  have he' : SSet.yonedaEquiv.symm p₀.edge = CechTruncation.apexEdge Φ :=
    Equiv.symm_apply_apply _ _
  rw [he'] at he
  refine ⟨V, hV, isColimitDiagram_of_isLocalizationMorphism_apexEdge (P := P) hΦ
    ((isLocalizationMorphism_iff_mem_arrowsInvertedBy P _).2 ⟨?_, fun z hz ↦ he z hz⟩)
      (hΦout.trans ?_)⟩
  · have h : edgeTarget (CechTruncation.apexEdge Φ) = F.val := by
      rw [← he']
      exact (edge_δ_zero _).symm.trans
        ((congrArg ((presheaves C).δ 0) (Equiv.apply_symm_apply _ _)).trans p₀.tgt_eq)
    rw [h]
    exact (mem_fullSubcategory_obj_zero P _).1 F.property
  · exact hN

/-- **HTT Lemma 6.2.4.5, on path components.** Let `C` be a small ∞-category with a Grothendieck
topology `J` and `p : F' ⟶ F` a morphism of sheaves on `C`. Suppose that for every object `c` and
every `s ∈ π₀ F(c)` there are maps `g i : x i ⟶ c` which generate a covering sieve and components of
`F'(x i)` whose images in `π₀ F(x i)` are the restrictions of `s` along the `g i`. Then `p` is an
effective epimorphism in the ∞-category of sheaves. -/
theorem isEffectiveEpimorphism_of_forall_family
    {F' F : (sheavesOnSite J : SSet.{u + 1}) _⦋0⦌} (p : (sheavesOnSite J : SSet.{u + 1}).Edge F' F)
    (hp : ∀ (c : C _⦋0⦌) (s : π₀ (presheaves.kanValue F.val c).obj),
      ∃ (A : Type u) (x : A → C _⦋0⦌) (g : ∀ i, C.Edge (x i) c),
        sieveEquivObjectSieve c (Sieve.ofArrows (fun i ↦ HomotopyCategory.mk (x i))
          fun i ↦ homMk (g i)) ∈ J.sieves c ∧
          ∀ i, ∃ s' : π₀ (presheaves.kanValue F'.val (x i)).obj,
            mapπ₀ (presheaves.kanValueMap (p.map (sheavesOnSite J).ι) (x i)).hom s' =
              mapπ₀ (presheaves.kanRestriction F.val (g i)).hom s) :
    IsEffectiveEpimorphism p :=
  isEffectiveEpimorphism_of_isLocallySurjective p (.of_forall_family hp)

end SiteSheaves

end

end HigherToposTheory
