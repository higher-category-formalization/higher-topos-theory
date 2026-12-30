module

public import HigherToposTheory.Chapter6.ZeroToposClassification
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.PresheafOvercategoryEquivalence
public import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter5.SmallCartesianTotal
import HigherToposTheory.Chapter5.IdempotentCompletionSlice
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.IndAmbientArrows
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.FixedTargetSliceComparison
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter3.SharpCategoricalEquivalences
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.CartesianBaseChangeEquivalence
import all HigherToposTheory.Chapter5.OvercategoryCompleteCompactness
import all HigherToposTheory.Chapter5.AdjointCompactObjects
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import all HigherToposTheory.Chapter5.PresheafOvercategoryEquivalence
import all HigherToposTheory.Chapter2.RightMappingComparison
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import LeanFormalizations.InfinityCosmos.CoherentEndpointPushoutProduct

/-!
# Presentable ∞-categories and slice presentability

Formalization of the presentability definitions and slice stability needed for HTT §6.1.1:

- **HTT Definition 5.5.0.1 (`IsPresentableQuasicategory`)**: a quasicategory is presentable
  (relative to smallness universe `u`) if it is locally `u`-small, `κ`-accessible for some
  `u`-small regular cardinal `κ` (`IsKappaAccessibleQuasicategory`), and admits all `u`-small
  colimits (`PresheafAmbient.AdmitsSmallColimits`).
- **Invariance**: presentability and small-colimit preservation are invariant under categorical
  equivalences and under universe lifts `SSet.uliftFunctor` at fixed smallness universe `u`.
- **HTT Corollary 5.4.6.7 (`isKappaAccessibleQuasicategory_simplicialOvercategory_of_small`)**: if
  `C` is locally small and `κ`-accessible, then so is `simplicialOvercategory p` for every small
  diagram `p : K ⟶ C`. Accessibility has the form (3) of HTT Proposition 5.4.2.2;
  `Chapter6/OvercategoryAccessibility` states the corollary with HTT Definition 5.4.2.1.
- **HTT Proposition 5.5.3.10 (for a vertex `p : Δ[0] ⟶ C`)**: if `C` is presentable, then
  `simplicialOvercategory p` and `fixedTargetArrowFiber p` are presentable.
- **Terminal slice equivalence**: if `C` admits finite limits (`AdmitsFiniteColimits C.op`), then
  `C` has a final object `t`, and `C ≃ C_{/t} ≃ C^{/t}`, so presentability of the fiber over `t`
  implies presentability of `C`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Local smallness, accessibility, and presentability (HTT Definition 5.5.0.1) -/

/-- Local `u`-smallness of a quasicategory in `SSet.{v}`: every right mapping space is
essentially `u`-small (HTT §5.4.1 / Proposition 5.4.1.7). -/
@[expose] def IsLocallySmallQuasicategory (C : SSet.{v}) : Prop :=
  ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{u, v} (rightMappingSpace x y)

/-- Accessibility of a quasicategory in `SSet.{v}` at smallness universe `u` (HTT Definition
5.4.2.1 / Proposition 5.4.2.2): locally `u`-small and `κ`-accessible for some `u`-small
regular cardinal `κ`. -/
@[expose] def IsAccessibleQuasicategory (C : SSet.{v}) : Prop :=
  IsLocallySmallQuasicategory.{u, v} C ∧
    ∃ κ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{v, u, u} C κ

/-- **HTT Definition 5.5.0.1.** A quasicategory `C : SSet.{v}` is presentable (at smallness
universe `u`) if it is accessible and admits all `u`-small colimits. -/
@[expose] def IsPresentableQuasicategory (C : SSet.{v}) : Prop :=
  IsAccessibleQuasicategory.{u, v} C ∧ PresheafAmbient.AdmitsSmallColimits.{u, v} C

/-! ### Section 2: Helper lemmas on homotopy, smallness, and categorical equivalences -/

private theorem isFullyFaithful_comp {A B C : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    [C.Quasicategory] {f : A ⟶ B} {g : B ⟶ C}
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap] at hf hg ⊢
  intro x y
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let : (rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace ((f ≫ g).app (op ⦋0⦌) x) ((f ≫ g).app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  have hEq : rightMappingSpaceMap (f ≫ g) x y =
      rightMappingSpaceMap f x y ≫
        rightMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) := by
    apply (rightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    have hL : (rightMappingSpaceHomEquiv _ _ _ (rightMappingSpaceMap (f ≫ g) x y)).val =
        (rightMappingSpaceHomEquiv _ x y (𝟙 _)).val ≫ (f ≫ g) := by
      rw [← Category.id_comp (rightMappingSpaceMap (f ≫ g) x y), rightMappingSpaceMap_homEquiv]
    have hR : (rightMappingSpaceHomEquiv _ _ _
        (rightMappingSpaceMap f x y ≫
          rightMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))).val =
        ((rightMappingSpaceHomEquiv _ x y (𝟙 _)).val ≫ f) ≫ g := by
      rw [rightMappingSpaceMap_homEquiv, ← Category.id_comp (rightMappingSpaceMap f x y),
        rightMappingSpaceMap_homEquiv]
    exact hL.trans ((Category.assoc _ _ _).symm.trans hR.symm)
  rw [hEq]
  exact (geometricEquivalence_iff_homotopyInverse _).1
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse (hf x y))
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hg (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))))

private theorem quasicategory_of_iso {X Y : SSet.{v}} (e : X ≅ Y) [Y.Quasicategory] :
    X.Quasicategory := by
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso e.hom)
  exact quasicategory_of_innerFibration e.hom

private theorem homMk_surjective {X : SSet.{v}} [X.Quasicategory]
    {x y : X _⦋0⦌} (g : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    ∃ e : X.Edge x y, HomotopyCategory.homMk e = g := by
  suffices h : ∀ {a b : X.HomotopyCategory} (m : a ⟶ b),
      ∃ e : X.Edge (HomotopyCategory.objEquiv a) (HomotopyCategory.objEquiv b),
        HomotopyCategory.homMk e = m from h g
  intro a b m
  induction m using SSet.HomotopyCategory.hom_rec with
  | homMk e => exact ⟨e, rfl⟩
  | comp m₁ m₂ hm₁ hm₂ =>
    obtain ⟨e₁, rfl⟩ := hm₁
    obtain ⟨e₂, rfl⟩ := hm₂
    obtain ⟨⟨p, hp⟩⟩ := Truncated.Quasicategory₂.fill21 e₁.toTruncated e₂.toTruncated
    exact ⟨Edge.ofTruncated p,
      (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.ofTruncated hp)).symm⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_precomp_iso {K L C : SSet.{v}} [C.Quasicategory]
    (e : K ≅ L) (g : simplicialJoin L (Δ[0] : SSet.{v}) ⟶ C) (h : IsColimitDiagram g) :
    IsColimitDiagram (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ g) := by
  let p := simplicialJoinInl L Δ[0] ≫ g
  let t := (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨g, rfl⟩
  let c := SSet.yonedaEquiv t
  let f := simplicialUndercategoryChange (r := e.hom ≫ p) p e.hom (𝟙 C) (by simp)
  have hc0 : IsInfinityColimit p c := by
    rw [isInfinityColimit_iff_isColimitDiagram]
    have hVal : (simplicialUndercategoryVertexEquiv p c).val = g := by
      rw [simplicialUndercategoryVertexEquiv_apply_val]
      dsimp only [c, t]
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rwa [hVal]
  have hc := ((isCofinal_of_isIso e.hom).isInitial_simplicialUndercategoryRestrict_iff p c).1 hc0
  change IsInfinityColimit (e.hom ≫ p) (f.app (op ⦋0⦌) c) at hc
  have h' := (isInfinityColimit_iff_isColimitDiagram _ _).1 hc
  have hEq : (simplicialUndercategoryVertexEquiv (e.hom ≫ p) (f.app (op ⦋0⦌) c)).val =
      simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ g := by
    rw [simplicialUndercategoryVertexEquiv_apply_val]
    have h1 := simplicialUndercategoryHomEquiv_change (r := e.hom ≫ p) p e.hom (𝟙 C) (by simp) t
    have ht : (simplicialUndercategoryHomEquiv p Δ[0] t).val = g := by
      dsimp only [t]; rw [Equiv.apply_symm_apply]
    have hcEq : SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) c) = t ≫ f := by
      dsimp only [c]
      rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
    rw [hcEq, h1, ht, Category.comp_id]
  rwa [hEq] at h'

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_precomp_iso_iff {K L C : SSet.{v}} [C.Quasicategory]
    (e : K ≅ L) (g : simplicialRightCone L ⟶ C) :
    IsColimitDiagram (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ g) ↔
      IsColimitDiagram g := by
  refine ⟨fun h ↦ ?_, isColimitDiagram_precomp_iso e g⟩
  have h' := isColimitDiagram_precomp_iso e.symm _ h
  have hComp : simplicialJoinBifunctor.map (e.symm.hom ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
      (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ g) = g := by
    rw [← Category.assoc, ← Functor.map_comp]
    have hid : (e.symm.hom ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{v})) = 𝟙 _ := by
      rw [prod_comp, Iso.symm_hom, Iso.inv_hom_id, Category.id_comp]; rfl
    rw [hid, CategoryTheory.Functor.map_id, Category.id_comp]
  rwa [hComp] at h'

private theorem uliftTensor_app {X Y : SSet.{v}} (d : SimplexCategoryᵒᵖ)
    (a : ((SSet.uliftFunctor.{w, v}).obj X).obj d)
    (b : ((SSet.uliftFunctor.{w, v}).obj Y).obj d) :
    (Functor.LaxMonoidal.μ SSet.uliftFunctor.{w, v} X Y).app d ⟨a, b⟩ = ⟨⟨a.down, b.down⟩⟩ := by
  apply ULift.ext
  apply Prod.ext
  · exact congrArg ULift.down
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_fst SSet.uliftFunctor.{w, v} X Y) d) ⟨a, b⟩)
  · exact congrArg ULift.down
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_snd SSet.uliftFunctor.{w, v} X Y) d) ⟨a, b⟩)

/-- Homotopy of maps into a quasicategory is preserved by the universe lift. The homotopy is
transported through the contractible Kan cylinder criterion of HTT Proposition 2.2.5.7. -/
private theorem areHomotopic_uliftFunctor_map {A B : SSet.{v}} [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) :
    AreHomotopic ((SSet.uliftFunctor.{w, v}).map f) ((SSet.uliftFunctor.{w, v}).map g) := by
  let L := SSet.uliftFunctor.{w, v}
  let J := SSet.coherentIso.{v}
  let : (L.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  let : J.KanComplex := coherentIso_kanComplex
  let : (L.obj J).KanComplex := (kanComplex_ulift_iff J).2 inferInstance
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).1 h
  have hEnd (x : J _⦋0⦌) :
      CartesianMonoidalCategory.lift (𝟙 (L.obj A)) (SSet.const (ULift.up x : (L.obj J) _⦋0⦌)) ≫
        (Functor.LaxMonoidal.μ L A J ≫ L.map H) =
      L.map (CartesianMonoidalCategory.lift (𝟙 A) (SSet.const x) ≫ H) := by
    rw [L.map_comp, ← Category.assoc]
    congr 1
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
    exact uliftTensor_app d a _
  exact (areHomotopic_iff_exists_contractibleKanCylinder_hom
    ((isWeaklyContractible_ulift_iff J).2 coherentIso_isWeaklyContractible)
    (x := ULift.up SSet.coherentIso.x₀) (y := ULift.up SSet.coherentIso.x₁)
    (fun hxy ↦ coherentIso_x₀_ne_x₁ (congrArg ULift.down hxy)) _ _).2
    ⟨_, (hEnd _).trans (congrArg L.map h₀), (hEnd _).trans (congrArg L.map h₁)⟩

private theorem isEssentiallySmallSpace_of_homotopyInverse {X Y : SSet.{v}}
    [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) (hf : HasSimplicialHomotopyInverse f)
    (hX : IsEssentiallySmallSpace.{u, v} X) : IsEssentiallySmallSpace.{u, v} Y := by
  obtain ⟨K, hKs, hKk, g, hg⟩ := hX
  exact ⟨K, hKs, hKk, g ≫ f, simplicialGeometricWeakEquivalences.comp_mem _ _ hg
    (simplicialGeometricWeakEquivalences_of_homotopyInverse hf)⟩

/-- Local smallness is invariant under categorical equivalence. -/
theorem IsLocallySmallQuasicategory.of_categoricalEquivalences {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : SSet.categoricalEquivalences e)
    (hC : IsLocallySmallQuasicategory.{u, v} C) : IsLocallySmallQuasicategory.{u, v} D := by
  obtain ⟨g, hge, heg⟩ := (SSet.categoricalEquivalences_iff_exists_inverse e).1 he
  have hgeCat : SSet.categoricalEquivalences g :=
    (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨e, heg, hge⟩
  have hgFF := ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse g).1
    hgeCat).2
  intro x y
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let : (rightMappingSpace (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  have hInv := (rightMappingInverse_iff_shared g x y).2 (hgFF x y)
  obtain ⟨r, hr1, hr2⟩ := hInv
  exact isEssentiallySmallSpace_of_homotopyInverse r ⟨rightMappingSpaceMap g x y, hr2, hr1⟩
    (hC (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y))

private theorem exists_homotopic_cone_of_base_homotopy {K D : SSet.{v}} [D.Quasicategory]
    (c₀ : simplicialRightCone K ⟶ D) {d : K ⟶ D}
    (hBaseH : AreHomotopic (simplicialRightConeDiagram.app K ≫ c₀) d) :
    ∃ c : simplicialRightCone K ⟶ D,
      simplicialRightConeDiagram.app K ≫ c = d ∧ AreHomotopic c₀ c := by
  obtain ⟨H, hH0, hH1⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentCylinder_of_functionSpaceIsoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hBaseH)
  let j : K ⟶ simplicialRightCone K := simplicialRightConeDiagram.app K
  let : Mono j := mono_rightConeInclusion K
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j
    SSet.coherentIso.sourceInclusion.{v}
  have hAnod : categoricalAnodyneExtensions sq.ι :=
    categoricalAnodyneExtensions_coherentSource_pushoutProduct sq
  let topMap : simplicialRightCone K ⊗ (Δ[0] : SSet.{v}) ⟶ D :=
    CartesianMonoidalCategory.fst _ _ ≫ c₀
  have hCompat : (j ▷ (Δ[0] : SSet.{v})) ≫ topMap =
      (K ◁ SSet.coherentIso.sourceInclusion.{v}) ≫ H := by
    dsimp only [topMap]
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, ← hH0]
    have hEq : CartesianMonoidalCategory.fst K (Δ[0] : SSet.{v}) ≫
        CartesianMonoidalCategory.lift (𝟙 K) (SSet.const SSet.coherentIso.x₀) =
        K ◁ SSet.coherentIso.sourceInclusion.{v} := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.coherentIso.sourceInclusion_eq_const, SSet.comp_const]
    rw [← hEq, Category.assoc]
    rfl
  let descMap : sq.pt ⟶ D := sq.isPushout.desc topMap H hCompat
  have hSq : CommSq descMap sq.ι (terminal.from D) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  have hLiftProp : HasLiftingProperty sq.ι (terminal.from D) :=
    ((quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance) sq.ι hAnod
  obtain ⟨l⟩ := (hLiftProp.sq_hasLift hSq).exists_lift
  let c : simplicialRightCone K ⟶ D :=
    CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone K)) (SSet.const SSet.coherentIso.x₁) ≫ l.l
  refine ⟨c, ?_, ?_⟩
  · dsimp only [c]
    have hLift : j ≫ CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone K))
        (SSet.const SSet.coherentIso.x₁) =
        CartesianMonoidalCategory.lift (𝟙 K) (SSet.const SSet.coherentIso.x₁) ≫
          (j ▷ SSet.coherentIso.{v}) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, hLift, Category.assoc]
    have hR : (j ▷ SSet.coherentIso.{v}) ≫ l.l = H := by
      have hInr : sq.inr ≫ sq.ι = j ▷ SSet.coherentIso.{v} := sq.inr_ι
      rw [← hInr, Category.assoc, l.fac_left]
      exact sq.isPushout.inr_desc topMap H hCompat
    rw [hR]
    exact hH1
  · apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    refine LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder l.l ?_ rfl
    have h0 : CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone K))
        (SSet.const SSet.coherentIso.x₀) =
        CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone K))
          (stdSimplex.isTerminalObj₀.from (simplicialRightCone K)) ≫
          (simplicialRightCone K ◁ SSet.coherentIso.sourceInclusion.{v}) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.coherentIso.sourceInclusion_eq_const, SSet.comp_const]
    have hL : (simplicialRightCone K ◁ SSet.coherentIso.sourceInclusion.{v}) ≫ l.l = topMap := by
      have hInl : sq.inl ≫ sq.ι = simplicialRightCone K ◁ SSet.coherentIso.sourceInclusion.{v} :=
        sq.inl_ι
      rw [← hInl, Category.assoc, l.fac_left]
      exact sq.isPushout.inl_desc topMap H hCompat
    rw [h0, Category.assoc, hL]
    simp [topMap]

/-- Transferring a colimit diagram along a categorical equivalence. -/
theorem exists_colimitDiagram_of_categoricalEquivalences {K C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : SSet.categoricalEquivalences e)
    (hC : ∀ d : K ⟶ C, ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = d ∧ IsColimitDiagram q)
    (d : K ⟶ D) :
    ∃ q : simplicialRightCone K ⟶ D,
      simplicialRightConeDiagram.app K ≫ q = d ∧ IsColimitDiagram q := by
  obtain ⟨g, _, hge⟩ := (SSet.categoricalEquivalences_iff_exists_inverse e).1 he
  obtain ⟨q₀, hq₀, hcol₀⟩ := hC (d ≫ g)
  have hcol₁ : IsColimitDiagram (q₀ ≫ e) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences he q₀).2 hcol₀
  have hgeH : AreHomotopic (g ≫ e) (𝟙 D) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hge
  have hBaseH : AreHomotopic (simplicialRightConeDiagram.app K ≫ (q₀ ≫ e)) d := by
    rw [← Category.assoc, hq₀, Category.assoc]
    simpa only [Category.comp_id] using hgeH.comp_left d
  obtain ⟨q, hqBase, hqHom⟩ := exists_homotopic_cone_of_base_homotopy (q₀ ≫ e) hBaseH
  exact ⟨q, hqBase, (isColimitDiagram_iff_of_areHomotopic hqHom).1 hcol₁⟩

/-- Existence of `u`-small colimits is invariant under categorical equivalence. -/
theorem admitsSmallColimits_of_categoricalEquivalences {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : SSet.categoricalEquivalences e)
    (hC : PresheafAmbient.AdmitsSmallColimits.{u, v} C) :
    PresheafAmbient.AdmitsSmallColimits.{u, v} D :=
  fun {_} _ d ↦ exists_colimitDiagram_of_categoricalEquivalences he (fun d' ↦ hC d') d

/-- Existence of `u`-small `κ`-filtered colimits is invariant under categorical equivalence. -/
theorem hasSmallKappaFilteredColimits_of_categoricalEquivalences {C D : SSet.{v}}
    [D.Quasicategory] {e : C ⟶ D} (he : SSet.categoricalEquivalences e)
    {κ : Cardinal.{w}} (hC : HasSmallKappaFilteredColimits.{v, w, u} C κ) :
    HasSmallKappaFilteredColimits.{v, w, u} D κ := by
  let : C.Quasicategory := hC.quasicategory
  exact ⟨inferInstance, hC.isRegular, fun {K} _ hK d ↦
    exists_colimitDiagram_of_categoricalEquivalences he (fun d' ↦ hC.exists_colimit hK d') d⟩

/-- Preservation of `u`-small colimits transfers across categorical equivalences and homotopies. -/
theorem preservesSmallColimits_iff_of_homotopic_equivalences {A A' B B' : SSet.{v}}
    [A.Quasicategory] [A'.Quasicategory] [B.Quasicategory] [B'.Quasicategory]
    {u₁ : A ⟶ A'} {u₀ : B ⟶ B'} (hu₁ : SSet.categoricalEquivalences u₁)
    (hu₀ : SSet.categoricalEquivalences u₀)
    {F : A ⟶ B} {g : A' ⟶ B'} (h : AreHomotopic (u₁ ≫ g) (F ≫ u₀)) :
    PresheafAmbient.PreservesSmallColimits.{u, v} F ↔
      PresheafAmbient.PreservesSmallColimits.{u, v} g := by
  constructor
  · intro hF K _ q hq
    obtain ⟨v₁, _, hv₁u₁⟩ := (SSet.categoricalEquivalences_iff_exists_inverse u₁).1 hu₁
    have hv₁u₁H : AreHomotopic (v₁ ≫ u₁) (𝟙 A') :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hv₁u₁
    have hqv₁ : IsColimitDiagram (q ≫ v₁) := by
      have hComp : AreHomotopic ((q ≫ v₁) ≫ u₁) q := by
        simpa only [Category.assoc, Category.comp_id] using hv₁u₁H.comp_left q
      exact (isColimitDiagram_comp_iff_of_categoricalEquivalences hu₁ (q ≫ v₁)).1
        ((isColimitDiagram_iff_of_areHomotopic hComp).2 hq)
    have hqv₁F : IsColimitDiagram ((q ≫ v₁) ≫ F) := hF (q ≫ v₁) hqv₁
    have hqv₁Fu₀ : IsColimitDiagram (((q ≫ v₁) ≫ F) ≫ u₀) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences hu₀ _).2 hqv₁F
    have hEq1 : AreHomotopic (((q ≫ v₁) ≫ F) ≫ u₀) (q ≫ (v₁ ≫ u₁) ≫ g) := by
      simpa only [Category.assoc] using h.symm.comp_left (q ≫ v₁)
    have hEq2 : AreHomotopic (q ≫ (v₁ ≫ u₁) ≫ g) (q ≫ g) := by
      simpa only [Category.assoc, Category.id_comp] using (hv₁u₁H.comp_right g).comp_left q
    exact (isColimitDiagram_iff_of_areHomotopic (hEq1.trans hEq2)).1 hqv₁Fu₀
  · intro hg K _ q hq
    have hqu₁ : IsColimitDiagram (q ≫ u₁) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences hu₁ q).2 hq
    have hqu₁g : IsColimitDiagram ((q ≫ u₁) ≫ g) := hg (q ≫ u₁) hqu₁
    have hEq : AreHomotopic ((q ≫ u₁) ≫ g) ((q ≫ F) ≫ u₀) := by
      simpa only [Category.assoc] using h.comp_left q
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences hu₀ (q ≫ F)).1
      ((isColimitDiagram_iff_of_areHomotopic hEq).1 hqu₁g)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- `κ`-compactness of an object is preserved by a categorical equivalence. -/
theorem isKappaCompactObject_of_categoricalEquivalences {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : SSet.categoricalEquivalences e)
    {κ : Cardinal.{w}} {x : C _⦋0⦌} (hx : IsKappaCompactObject.{v, w, u} κ x) :
    IsKappaCompactObject.{v, w, u} κ (e.app (op ⦋0⦌) x) := by
  refine ⟨hasSmallKappaFilteredColimits_of_categoricalEquivalences he hx.1, fun {K} _ hK c hc ↦ ?_⟩
  obtain ⟨g, hge, heg⟩ := (SSet.categoricalEquivalences_iff_exists_inverse e).1 he
  have hgeCat : SSet.categoricalEquivalences g :=
    (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨e, heg, hge⟩
  have hcgCol : IsColimitDiagram (c ≫ g) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences hgeCat c).2 hc
  have hxCG : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (simplicialUndercategoryProjection
        (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) (c ≫ g)) (simplicialRightConeDiagram.app K)) :=
    (isColimitDiagram_compactTestCone_iff x (c ≫ g)).1 (hx.2 hK (c ≫ g) hcgCol)
  have heFF := ((SimplicialMap.isGeometricEquivalence_iff e).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he)).1
  have hz1 : LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd (simplicialUndercategoryProjection
        (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) (c ≫ g)))
      (Over.mk (pullback.snd (simplicialUndercategoryProjection
        (SSet.const (e.app (op ⦋0⦌) x) : (Δ[0] : SSet.{v}) ⟶ D)) ((c ≫ g) ≫ e))) :=
    pointSliceRestriction_zigzag x (c ≫ g) e rfl fun y ↦ by
      rw [← leftMappingSpacePostcomp_eq_leftMappingSpaceMap]
      exact (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp e).1
        heFF x (SSet.yonedaEquiv (y ≫ c ≫ g))
  have hcgeCol : IsColimitDiagram (compactTestCone (e.app (op ⦋0⦌) x) ((c ≫ g) ≫ e)) :=
    (isColimitDiagram_compactTestCone_iff (e.app (op ⦋0⦌) x) ((c ≫ g) ≫ e)).2
      ((geometric_counit_iff hz1 (simplicialRightConeDiagram.app K)).1 hxCG)
  have hHomCE : AreHomotopic ((c ≫ g) ≫ e) c := by
    have hgeH : AreHomotopic (g ≫ e) (𝟙 D) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 heg
    simpa only [Category.assoc, Category.comp_id] using hgeH.comp_left c
  have hHomTest : AreHomotopic
      (compactTestCone (e.app (op ⦋0⦌) x) ((c ≫ g) ≫ e))
      (compactTestCone (e.app (op ⦋0⦌) x) c) := by
    unfold compactTestCone
    exact ((areHomotopic_uliftFunctor_map.{v, v + 1} hHomCE).comp_left
      (uliftJoinStdIso.{v, v + 1} K ⦋0⦌).inv).comp_right
      (printedCovariantYonedaRestriction (e.app (op ⦋0⦌) x))
  exact (isColimitDiagram_iff_of_areHomotopic hHomTest).1 hcgeCol

/-- `κ`-accessibility is invariant under categorical equivalence. -/
theorem isKappaAccessibleQuasicategory_of_categoricalEquivalences {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : SSet.categoricalEquivalences e)
    {κ : Cardinal.{w}} (hC : IsKappaAccessibleQuasicategory.{v, w, u} C κ) :
    IsKappaAccessibleQuasicategory.{v, w, u} D κ := by
  obtain ⟨hFilt, B, hBq, hBsmall, f, hfFF, hfComp, hGen⟩ := hC
  refine ⟨hasSmallKappaFilteredColimits_of_categoricalEquivalences he hFilt,
    B, hBq, hBsmall, f ≫ e, ?_, ?_, ?_⟩
  · let : B.Quasicategory := hBq
    exact isFullyFaithful_comp hfFF ((SimplicialMap.isGeometricEquivalence_iff e).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he)).1
  · intro b
    exact isKappaCompactObject_of_categoricalEquivalences he (hfComp b)
  · intro y
    have hEss := ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse e).1
      he).1
    obtain ⟨x₀, ⟨ix⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk y)
    let x := HomotopyCategory.objEquiv x₀
    have hxEq : HomotopyCategory.mk x = x₀ := HomotopyCategory.objEquiv.symm_apply_apply x₀
    obtain ⟨K, hKs, hKf, d, c, hcd, hcol, ⟨ic⟩⟩ := hGen x
    refine ⟨K, hKs, hKf, d, c ≫ e, ?_, (isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hcol, ?_⟩
    · rw [← Category.assoc, hcd, Category.assoc]
    · have h1 : HomotopyCategory.mk ((c ≫ e).app (op ⦋0⦌) (simplicialRightConeVertex K)) =
          (SSet.mapHomotopyCategory e).obj (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) := rfl
      rw [h1]
      exact ⟨(SSet.mapHomotopyCategory e).mapIso ic ≪≫
        (SSet.mapHomotopyCategory e).mapIso (eqToIso hxEq) ≪≫ ix⟩

/-- Accessibility is invariant under categorical equivalence. -/
theorem IsAccessibleQuasicategory.of_categoricalEquivalences {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : SSet.categoricalEquivalences e)
    (hC : IsAccessibleQuasicategory.{u, v} C) : IsAccessibleQuasicategory.{u, v} D :=
  ⟨hC.1.of_categoricalEquivalences he,
    hC.2.imp fun _ hκ ↦ isKappaAccessibleQuasicategory_of_categoricalEquivalences he hκ⟩

/-- Presentability is invariant under categorical equivalence. -/
theorem IsPresentableQuasicategory.of_categoricalEquivalences {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : SSet.categoricalEquivalences e)
    (hC : IsPresentableQuasicategory.{u, v} C) : IsPresentableQuasicategory.{u, v} D :=
  ⟨hC.1.of_categoricalEquivalences he, admitsSmallColimits_of_categoricalEquivalences he hC.2⟩

/-- Presentability transfers in both directions across any categorical equivalence. -/
theorem isPresentableQuasicategory_iff_of_categoricalEquivalences {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : SSet.categoricalEquivalences e) :
    IsPresentableQuasicategory.{u, v} C ↔ IsPresentableQuasicategory.{u, v} D := by
  obtain ⟨g, hge, heg⟩ := (SSet.categoricalEquivalences_iff_exists_inverse e).1 he
  have hg : SSet.categoricalEquivalences g :=
    (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨e, heg, hge⟩
  exact ⟨IsPresentableQuasicategory.of_categoricalEquivalences he,
    IsPresentableQuasicategory.of_categoricalEquivalences hg⟩

/-! ### Section 3: Invariance under universe lifts at fixed smallness universe `u` -/

private def shrinkToAmbientIso (K : SSet.{max u v + 1}) [FunctorToTypes.Small.{u} K] :
    (SSet.uliftFunctor.{max u v + 1, max u v}).obj
      ((SSet.uliftFunctor.{max u v, u}).obj (FunctorToTypes.shrink.{u} K)) ≅ K :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ (equivShrink.{u} (K.obj d)).symm x.down.down
      invFun := fun x ↦ ULift.up (ULift.up (equivShrink.{u} (K.obj d) x))
      left_inv := fun x ↦ by
        rcases x with ⟨⟨y⟩⟩
        exact congrArg (fun z ↦ ULift.up (ULift.up z)) (Equiv.apply_symm_apply _ y)
      right_inv := fun x ↦ Equiv.symm_apply_apply _ x })
    (fun {d e} f ↦ by
      ext x
      change (equivShrink (K.obj e)).symm ((FunctorToTypes.shrink K).map f x.down.down) =
        K.map f ((equivShrink (K.obj d)).symm x.down.down)
      exact Equiv.symm_apply_apply (equivShrink (K.obj e)) _)

private theorem small_shrinkAmbient (K : SSet.{max u v + 1}) [FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u}
      ((SSet.uliftFunctor.{max u v, u}).obj (FunctorToTypes.shrink.{u} K)) :=
  fun _ ↦ Small.mk' (Equiv.ulift : ULift _ ≃ _)

private theorem lift_const_any {A B : SSet.{v}} (y : B _⦋0⦌) :
    (SSet.uliftFunctor.{w, v}).map (SSet.const (X := A) y) = SSet.const (ULift.up y) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  rfl

set_option backward.isDefEq.respectTransparency false in
private def liftRightMappingHom {C : SSet.{v}} (x y : C _⦋0⦌) :
    (SSet.uliftFunctor.{w, v}).obj (rightMappingSpace x y) ⟶
      rightMappingSpace (C := (SSet.uliftFunctor.{w, v}).obj C) (ULift.up x) (ULift.up y) :=
  let R := rightMappingSpace x y
  let a := rightMappingSpaceHomEquiv R x y (𝟙 R)
  (rightMappingSpaceHomEquiv ((SSet.uliftFunctor.{w, v}).obj R) (ULift.up x) (ULift.up y)).symm
    ⟨IndAmbient.liftCone.{v, w} (K := R) a.val,
      by
        have h1 := IndAmbient.liftCone_diagram.{v, w} (K := R) a.val
        change simplicialJoinInl ((SSet.uliftFunctor.{w, v}).obj R) Δ[0] ≫
          IndAmbient.liftCone.{v, w} (K := R) a.val = _
        change simplicialJoinInl ((SSet.uliftFunctor.{w, v}).obj R) Δ[0] ≫
          IndAmbient.liftCone.{v, w} (K := R) a.val =
          (SSet.uliftFunctor.{w, v}).map (simplicialJoinInl R Δ[0] ≫ a.val) at h1
        rw [h1, a.property.1, lift_const_any],
      by
        have h2 := IndAmbient.liftCone_point.{v, w} (K := R) a.val
        rw [h2, a.property.2, IndAmbient.lift_const]⟩

set_option backward.isDefEq.respectTransparency false in
private theorem liftRightMappingHom_homEquiv {T C : SSet.{v}} (x y : C _⦋0⦌)
    (g : T ⟶ rightMappingSpace x y) :
    (rightMappingSpaceHomEquiv ((SSet.uliftFunctor.{w, v}).obj T) (ULift.up x) (ULift.up y)
      ((SSet.uliftFunctor.{w, v}).map g ≫ liftRightMappingHom.{v, w} x y)).val =
      IndAmbient.liftCone.{v, w} (rightMappingSpaceHomEquiv T x y g).val := by
  rw [rightMappingSpaceHomEquiv_naturality, liftRightMappingHom, Equiv.apply_symm_apply,
    IndAmbient.liftCone_naturality]
  congr 1
  have h := rightMappingSpaceHomEquiv_naturality x y g (𝟙 (rightMappingSpace x y))
  rw [Category.comp_id] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_liftRightMappingHom {C : SSet.{v}} (x y : C _⦋0⦌) :
    IsIso (liftRightMappingHom.{v, w} x y) := by
  let F := SSet.uliftFunctor.{w, v}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{v, w}
  have hBij (T : SSet.{v}) : Function.Bijective
      (fun g : T ⟶ rightMappingSpace x y ↦ F.map g ≫ liftRightMappingHom.{v, w} x y) := by
    refine ⟨?_, ?_⟩
    · intro g₁ g₂ h
      have hVal := congrArg (fun m ↦ (rightMappingSpaceHomEquiv (X := F.obj C) (F.obj T)
        (ULift.up x) (ULift.up y) m).val) h
      have h1 := liftRightMappingHom_homEquiv.{v, w} x y g₁
      have h2 := liftRightMappingHom_homEquiv.{v, w} x y g₂
      have hLift : IndAmbient.liftCone.{v, w} (rightMappingSpaceHomEquiv T x y g₁).val =
          IndAmbient.liftCone.{v, w} (rightMappingSpaceHomEquiv T x y g₂).val :=
        h1.symm.trans (hVal.trans h2)
      apply (rightMappingSpaceHomEquiv T x y).injective
      apply Subtype.ext
      apply ff.map_injective
      exact (cancel_epi (uliftJoinStdIso.{v, w} T ⦋0⦌).inv).1 hLift
    · intro k
      let a := rightMappingSpaceHomEquiv (X := F.obj C) (F.obj T) (ULift.up x) (ULift.up y) k
      let a₀ : simplicialRightCone T ⟶ C := IndAmbient.descendCone.{v, w} (J := T) a.val
      have ha₀_inl : simplicialJoinInl T Δ[0] ≫ a₀ = SSet.const x := by
        apply ff.map_injective
        have h1 := IndAmbient.liftCone_diagram.{v, w} (K := T) a₀
        rw [IndAmbient.liftCone_descendCone] at h1
        exact h1.symm.trans (a.property.1.trans (lift_const_any x).symm)
      have ha₀_inr : simplicialJoinInr T Δ[0] ≫ a₀ = SSet.const y := by
        apply ff.map_injective
        apply (cancel_epi (uliftStdIso.{v, w} ⦋0⦌).inv).1
        have h2 := IndAmbient.liftCone_point.{v, w} (K := T) a₀
        rw [IndAmbient.liftCone_descendCone] at h2
        rw [← h2, IndAmbient.lift_const]
        exact a.property.2
      let g := (rightMappingSpaceHomEquiv T x y).symm ⟨a₀, ha₀_inl, ha₀_inr⟩
      refine ⟨g, (rightMappingSpaceHomEquiv (X := F.obj C) (F.obj T) (ULift.up x) (ULift.up y)).injective
        (Subtype.ext ?_)⟩
      rw [liftRightMappingHom_homEquiv]
      dsimp only [g]
      rw [Equiv.apply_symm_apply]
      exact IndAmbient.liftCone_descendCone a.val
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro d
  apply (CategoryTheory.isIso_iff_bijective _).2
  let e := uliftStdIso.{v, w} d.unop
  let m := liftRightMappingHom.{v, w} x y
  let L : (SSet.stdSimplex.obj d.unop ⟶ F.obj (rightMappingSpace x y)) ≃
      (SSet.stdSimplex.obj d.unop ⟶ rightMappingSpace x y) :=
    (Iso.homCongr e (Iso.refl _)).symm.trans ff.homEquiv.symm
  let R : (F.obj (SSet.stdSimplex.obj d.unop) ⟶
      rightMappingSpace (C := F.obj C) (ULift.up x) (ULift.up y)) ≃
      (SSet.stdSimplex.obj d.unop ⟶
      rightMappingSpace (C := F.obj C) (ULift.up x) (ULift.up y)) :=
    Iso.homCongr e (Iso.refl _)
  let E : (F.obj (rightMappingSpace x y)).obj d ≃
      (SSet.stdSimplex.obj d.unop ⟶ rightMappingSpace x y) :=
    SSet.yonedaEquiv.symm.trans L
  have h (a : (F.obj (rightMappingSpace x y)).obj d) :
      SSet.yonedaEquiv (R (F.map (E a) ≫ m)) = m.app d a := by
    have hw : e.inv ≫ F.map (E a) = SSet.yonedaEquiv.symm a := by
      change e.inv ≫ ff.homEquiv (ff.homEquiv.symm (e.hom ≫ SSet.yonedaEquiv.symm a ≫ 𝟙 _)) = _
      rw [Equiv.apply_symm_apply, Category.comp_id, Iso.inv_hom_id_assoc]
    change SSet.yonedaEquiv ((e.inv ≫ (F.map (E a) ≫ m)) ≫ 𝟙 _) = _
    rw [Category.comp_id, ← Category.assoc, hw, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change Function.Bijective (fun a ↦ m.app d a)
  rw [← funext h]
  exact SSet.yonedaEquiv.bijective.comp (R.bijective.comp ((hBij _).comp E.bijective))

private def liftRightMappingIso {C : SSet.{v}} (x y : C _⦋0⦌) :
    (SSet.uliftFunctor.{w, v}).obj (rightMappingSpace x y) ≅
      rightMappingSpace (C := (SSet.uliftFunctor.{w, v}).obj C) (ULift.up x) (ULift.up y) :=
  letI := isIso_liftRightMappingHom.{v, w} x y
  asIso (liftRightMappingHom.{v, w} x y)

set_option backward.isDefEq.respectTransparency false in
private theorem liftRightMappingIso_naturality {C D : SSet.{v}} (f : C ⟶ D) (x y : C _⦋0⦌) :
    (SSet.uliftFunctor.{w, v}).map (rightMappingSpaceMap f x y) ≫
        (liftRightMappingIso.{v, w} (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).hom =
      (liftRightMappingIso.{v, w} x y).hom ≫
        rightMappingSpaceMap ((SSet.uliftFunctor.{w, v}).map f) (ULift.up x) (ULift.up y) := by
  let L := SSet.uliftFunctor.{w, v}
  apply (rightMappingSpaceHomEquiv (X := L.obj D) (L.obj (rightMappingSpace x y))
    (ULift.up (f.app (op ⦋0⦌) x)) (ULift.up (f.app (op ⦋0⦌) y))).injective
  apply Subtype.ext
  have hL : (rightMappingSpaceHomEquiv (X := L.obj D) (L.obj (rightMappingSpace x y))
      (ULift.up (f.app (op ⦋0⦌) x)) (ULift.up (f.app (op ⦋0⦌) y))
      (L.map (rightMappingSpaceMap f x y) ≫
        (liftRightMappingIso.{v, w} (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).hom)).val =
      IndAmbient.liftCone.{v, w} ((rightMappingSpaceHomEquiv _ x y (𝟙 _)).val ≫ f) := by
    change (rightMappingSpaceHomEquiv (X := L.obj D) _ _ _ (L.map (rightMappingSpaceMap f x y) ≫
      liftRightMappingHom.{v, w} (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))).val = _
    rw [liftRightMappingHom_homEquiv]
    congr 1
    rw [← Category.id_comp (rightMappingSpaceMap f x y), rightMappingSpaceMap_homEquiv]
  have hR : (rightMappingSpaceHomEquiv (X := L.obj D) (L.obj (rightMappingSpace x y))
      (ULift.up (f.app (op ⦋0⦌) x)) (ULift.up (f.app (op ⦋0⦌) y))
      ((liftRightMappingIso.{v, w} x y).hom ≫
        rightMappingSpaceMap (L.map f) (ULift.up x) (ULift.up y))).val =
      IndAmbient.liftCone.{v, w} ((rightMappingSpaceHomEquiv _ x y (𝟙 _)).val ≫ f) := by
    change (rightMappingSpaceHomEquiv (X := L.obj D) _ _ _ (liftRightMappingHom.{v, w} x y ≫
      rightMappingSpaceMap (L.map f) (ULift.up x) (ULift.up y))).val = _
    rw [rightMappingSpaceMap_homEquiv, liftRightMappingHom, Equiv.apply_symm_apply]
    unfold IndAmbient.liftCone
    rw [Category.assoc, Functor.map_comp]
    rfl
  exact hL.trans hR.symm

private theorem isEssentiallySmallSpace_ulift_iff (X : SSet.{max u v}) [X.KanComplex] :
    IsEssentiallySmallSpace.{u, max u v + 1}
      ((SSet.uliftFunctor.{max u v + 1, max u v}).obj X) ↔
      IsEssentiallySmallSpace.{u, max u v} X := by
  let L := SSet.uliftFunctor.{max u v + 1, max u v}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{max u v, max u v + 1}
  constructor
  · rintro ⟨K, hKs, hKk, f, hf⟩
    let : FunctorToTypes.Small.{u} K := hKs
    let : K.KanComplex := hKk
    let K₀ := (SSet.uliftFunctor.{max u v, u}).obj (FunctorToTypes.shrink.{u} K)
    let e : L.obj K₀ ≅ K := shrinkToAmbientIso.{u, v} K
    have hK₀Kan : K₀.KanComplex := by
      have hLiftKan : (L.obj K₀).KanComplex := kanComplex_of_iso e.hom
      exact (kanComplex_ulift_iff K₀).1 hLiftKan
    let f₀ : K₀ ⟶ X := ff.preimage (e.hom ≫ f)
    have hf₀ : simplicialGeometricWeakEquivalences f₀ := by
      rw [← simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{max u v, max u v + 1}]
      change simplicialGeometricWeakEquivalences (L.map (ff.preimage (e.hom ≫ f)))
      rw [ff.map_preimage]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso e.hom) hf
    exact ⟨K₀, small_shrinkAmbient.{u, v} K, hK₀Kan, f₀, hf₀⟩
  · rintro ⟨K, hKs, hKk, f, hf⟩
    let : FunctorToTypes.Small.{u} K := hKs
    let : K.KanComplex := hKk
    exact ⟨L.obj K, IndAmbient.small_lift.{max u v, max u v + 1, u} K,
      (kanComplex_ulift_iff K).2 hKk, L.map f,
      (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{max u v, max u v + 1} f).2 hf⟩

/-- Local smallness is invariant under the one-step universe lift `SSet.uliftFunctor`. -/
theorem IsLocallySmallQuasicategory.ulift_iff (C : SSet.{max u v}) [C.Quasicategory] :
    IsLocallySmallQuasicategory.{u, max u v + 1}
      ((SSet.uliftFunctor.{max u v + 1, max u v}).obj C) ↔
      IsLocallySmallQuasicategory.{u, max u v} C := by
  let L := SSet.uliftFunctor.{max u v + 1, max u v}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  constructor
  · intro h x y
    let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
    let : (L.obj (rightMappingSpace x y)).KanComplex := (kanComplex_ulift_iff _).2 inferInstance
    let : (rightMappingSpace (C := L.obj C) (ULift.up x) (ULift.up y)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    have hL : IsEssentiallySmallSpace.{u, max u v + 1} (L.obj (rightMappingSpace x y)) :=
      essentiallySmallSpace_iso (liftRightMappingIso.{max u v, max u v + 1} x y).symm
        (h (ULift.up x) (ULift.up y))
    exact (isEssentiallySmallSpace_ulift_iff.{u, v} (rightMappingSpace x y)).1 hL
  · intro h x y
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
    exact essentiallySmallSpace_iso (liftRightMappingIso.{max u v, max u v + 1} x y)
      ((isEssentiallySmallSpace_ulift_iff.{u, v} (rightMappingSpace x y)).2 (h x y))

set_option backward.isDefEq.respectTransparency false in
/-- Full faithfulness is invariant under `SSet.uliftFunctor`. -/
theorem isFullyFaithful_ulift_iff {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) :
    SimplicialMap.IsFullyFaithful ((SSet.uliftFunctor.{w, v}).map f) ↔
      SimplicialMap.IsFullyFaithful f := by
  let L := SSet.uliftFunctor.{w, v}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (L.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap,
    SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap]
  constructor
  · intro h x y
    let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
    let : (rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let : (L.obj (rightMappingSpace x y)).KanComplex := (kanComplex_ulift_iff _).2 inferInstance
    let : (L.obj (rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))).KanComplex :=
      (kanComplex_ulift_iff _).2 inferInstance
    let : (rightMappingSpace (C := L.obj C) (ULift.up x) (ULift.up y)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace (C := L.obj D) ((L.map f).app (op ⦋0⦌) (ULift.up x))
        ((L.map f).app (op ⦋0⦌) (ULift.up y))).KanComplex := rightMappingSpace_kanComplex _ _
    have hG : simplicialGeometricWeakEquivalences (rightMappingSpaceMap (L.map f) (ULift.up x) (ULift.up y)) :=
      simplicialGeometricWeakEquivalences_of_homotopyInverse (h (ULift.up x) (ULift.up y))
    have hGL : simplicialGeometricWeakEquivalences (L.map (rightMappingSpaceMap f x y)) := by
      have hNat := liftRightMappingIso_naturality.{v, w} f x y
      have hComp : simplicialGeometricWeakEquivalences
          (L.map (rightMappingSpaceMap f x y) ≫ (liftRightMappingIso.{v, w} _ _).hom) := by
        rw [hNat]
        exact simplicialGeometricWeakEquivalences.comp_mem _ _
          (simplicialGeometricWeakEquivalences.of_isIso _) hG
      exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ _).1 hComp
    have hF : simplicialGeometricWeakEquivalences (rightMappingSpaceMap f x y) :=
      (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{v, w} _).1 hGL
    exact (geometricEquivalence_iff_homotopyInverse _).1 hF
  · intro h x y
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
    let : (rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let : (L.obj (rightMappingSpace x y)).KanComplex := (kanComplex_ulift_iff _).2 inferInstance
    let : (L.obj (rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))).KanComplex :=
      (kanComplex_ulift_iff _).2 inferInstance
    let : (rightMappingSpace (C := L.obj C) (ULift.up x) (ULift.up y)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace (C := L.obj D) ((L.map f).app (op ⦋0⦌) (ULift.up x))
        ((L.map f).app (op ⦋0⦌) (ULift.up y))).KanComplex := rightMappingSpace_kanComplex _ _
    have hGL : simplicialGeometricWeakEquivalences (L.map (rightMappingSpaceMap f x y)) :=
      (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{v, w} _).2
        (simplicialGeometricWeakEquivalences_of_homotopyInverse (h x y))
    have hNat := liftRightMappingIso_naturality.{v, w} f x y
    have hG : simplicialGeometricWeakEquivalences
        (rightMappingSpaceMap (L.map f) (ULift.up x) (ULift.up y)) := by
      have hComp : simplicialGeometricWeakEquivalences
          ((liftRightMappingIso.{v, w} x y).hom ≫
            rightMappingSpaceMap (L.map f) (ULift.up x) (ULift.up y)) := by
        rw [← hNat]
        exact simplicialGeometricWeakEquivalences.comp_mem _ _ hGL
          (simplicialGeometricWeakEquivalences.of_isIso
            (liftRightMappingIso.{v, w} (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).hom)
      exact (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso _ _).1 hComp
    exact (geometricEquivalence_iff_homotopyInverse _).1 hG

set_option backward.isDefEq.respectTransparency false in
/-- Existence of `u`-small colimits is invariant under the one-step universe lift. -/
theorem admitsSmallColimits_ulift_iff (C : SSet.{max u v}) [C.Quasicategory] :
    PresheafAmbient.AdmitsSmallColimits.{u, max u v + 1}
      ((SSet.uliftFunctor.{max u v + 1, max u v}).obj C) ↔
      PresheafAmbient.AdmitsSmallColimits.{u, max u v} C := by
  let L := SSet.uliftFunctor.{max u v + 1, max u v}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{max u v, max u v + 1}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  constructor
  · intro hC K hKs d
    let : FunctorToTypes.Small.{u} K := hKs
    let : FunctorToTypes.Small.{u} (L.obj K) := IndAmbient.small_lift.{max u v, max u v + 1, u} K
    obtain ⟨c', hc'Base, hc'Col⟩ := hC (L.map d)
    refine ⟨IndAmbient.descendCone.{max u v, max u v + 1} c', ?_, ?_⟩
    · apply ff.map_injective
      change L.map (simplicialRightConeDiagram.app K ≫ IndAmbient.descendCone c') = L.map d
      rw [← IndAmbient.liftCone_diagram, IndAmbient.liftCone_descendCone]
      exact hc'Base
    · rw [← IndAmbient.isColimitDiagram_liftCone_iff.{max u v, max u v + 1},
        IndAmbient.liftCone_descendCone]
      exact hc'Col
  · intro hC K hKs d
    let : FunctorToTypes.Small.{u} K := hKs
    let K₀ := (SSet.uliftFunctor.{max u v, u}).obj (FunctorToTypes.shrink.{u} K)
    let : FunctorToTypes.Small.{u} K₀ := small_shrinkAmbient.{u, v} K
    let e : L.obj K₀ ≅ K := shrinkToAmbientIso.{u, v} K
    let d₀ : K₀ ⟶ C := ff.preimage (e.hom ≫ d)
    obtain ⟨c₀, hc₀Base, hc₀Col⟩ := hC d₀
    let c : simplicialRightCone K ⟶ L.obj C :=
      simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 Δ[0]) ≫ IndAmbient.liftCone.{max u v, max u v + 1} c₀
    refine ⟨c, ?_, ?_⟩
    · dsimp only [c]
      change simplicialJoinInl K Δ[0] ≫ simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 Δ[0]) ≫
        IndAmbient.liftCone.{max u v, max u v + 1} c₀ = d
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
      change e.inv ≫ simplicialRightConeDiagram.app (L.obj K₀) ≫
        IndAmbient.liftCone.{max u v, max u v + 1} c₀ = d
      rw [IndAmbient.liftCone_diagram, hc₀Base, ff.map_preimage, Iso.inv_hom_id_assoc]
    · have hc₀Lift : IsColimitDiagram (IndAmbient.liftCone.{max u v, max u v + 1} c₀) :=
        (IndAmbient.isColimitDiagram_liftCone_iff c₀).2 hc₀Col
      exact (isColimitDiagram_precomp_iso_iff e.symm (IndAmbient.liftCone c₀)).2 hc₀Lift

set_option backward.isDefEq.respectTransparency false in
/-- Preservation of `u`-small colimits is invariant under the one-step universe lift. -/
theorem preservesSmallColimits_ulift_iff {C D : SSet.{max u v}}
    [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) :
    PresheafAmbient.PreservesSmallColimits.{u, max u v + 1}
      ((SSet.uliftFunctor.{max u v + 1, max u v}).map F) ↔
      PresheafAmbient.PreservesSmallColimits.{u, max u v} F := by
  let L := SSet.uliftFunctor.{max u v + 1, max u v}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (L.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  constructor
  · intro hF K hKs q hq
    let : FunctorToTypes.Small.{u} K := hKs
    let : FunctorToTypes.Small.{u} (L.obj K) := IndAmbient.small_lift.{max u v, max u v + 1, u} K
    have hqL : IsColimitDiagram (IndAmbient.liftCone.{max u v, max u v + 1} q) :=
      (IndAmbient.isColimitDiagram_liftCone_iff q).2 hq
    have hFL : IsColimitDiagram (IndAmbient.liftCone.{max u v, max u v + 1} q ≫ L.map F) :=
      hF (IndAmbient.liftCone q) hqL
    have hEq : IndAmbient.liftCone.{max u v, max u v + 1} q ≫ L.map F =
        IndAmbient.liftCone.{max u v, max u v + 1} (q ≫ F) := by
      unfold IndAmbient.liftCone
      rw [Category.assoc, Functor.map_comp]
    rw [hEq, IndAmbient.isColimitDiagram_liftCone_iff] at hFL
    exact hFL
  · intro hF K hKs q hq
    let : FunctorToTypes.Small.{u} K := hKs
    let K₀ := (SSet.uliftFunctor.{max u v, u}).obj (FunctorToTypes.shrink.{u} K)
    let : FunctorToTypes.Small.{u} K₀ := small_shrinkAmbient.{u, v} K
    let e : L.obj K₀ ≅ K := shrinkToAmbientIso.{u, v} K
    let q' : simplicialRightCone (L.obj K₀) ⟶ L.obj C :=
      simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Δ[0]) ≫ q
    let q₀ : simplicialRightCone K₀ ⟶ C := IndAmbient.descendCone.{max u v, max u v + 1} q'
    have hq₀ : IsColimitDiagram q₀ := by
      rw [← IndAmbient.isColimitDiagram_liftCone_iff.{max u v, max u v + 1},
        IndAmbient.liftCone_descendCone]
      exact (isColimitDiagram_precomp_iso_iff e q).2 hq
    have hFq₀ : IsColimitDiagram (q₀ ≫ F) := hF q₀ hq₀
    have hFq' : IsColimitDiagram (q' ≫ L.map F) := by
      have hEq : IndAmbient.liftCone.{max u v, max u v + 1} (q₀ ≫ F) = q' ≫ L.map F := by
        unfold IndAmbient.liftCone
        rw [Functor.map_comp, ← Category.assoc]
        exact congrArg (· ≫ L.map F) (IndAmbient.liftCone_descendCone q')
      rw [← hEq, IndAmbient.isColimitDiagram_liftCone_iff]
      exact hFq₀
    exact (isColimitDiagram_precomp_iso_iff e (q ≫ L.map F)).1 (by
      simpa only [q', Category.assoc] using hFq')

set_option backward.isDefEq.respectTransparency false in
/-- Existence of `u`-small `κ`-filtered colimits is invariant under the one-step universe lift. -/
private theorem hasSmallKappaFilteredColimits_ulift_iff_local (C : SSet.{max u v}) [C.Quasicategory]
    (κ : Cardinal.{w}) :
    HasSmallKappaFilteredColimits.{max u v + 1, w, u}
      ((SSet.uliftFunctor.{max u v + 1, max u v}).obj C) κ ↔
      HasSmallKappaFilteredColimits.{max u v, w, u} C κ := by
  let L := SSet.uliftFunctor.{max u v + 1, max u v}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{max u v, max u v + 1}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  constructor
  · intro hC
    refine ⟨inferInstance, hC.isRegular, fun {K} hKs hK d ↦ ?_⟩
    let : FunctorToTypes.Small.{u} K := hKs
    let : FunctorToTypes.Small.{u} (L.obj K) := IndAmbient.small_lift.{max u v, max u v + 1, u} K
    have hKL : IsKappaFiltered (L.obj K) κ :=
      (isKappaFiltered_iff_shared _ _).2
        ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K κ).2
          ((isKappaFiltered_iff_shared _ _).1 hK))
    obtain ⟨c', hc'Base, hc'Col⟩ := hC.exists_colimit hKL (L.map d)
    refine ⟨IndAmbient.descendCone.{max u v, max u v + 1} c', ?_, ?_⟩
    · apply ff.map_injective
      change L.map (simplicialRightConeDiagram.app K ≫ IndAmbient.descendCone c') = L.map d
      rw [← IndAmbient.liftCone_diagram, IndAmbient.liftCone_descendCone]
      exact hc'Base
    · rw [← IndAmbient.isColimitDiagram_liftCone_iff.{max u v, max u v + 1},
        IndAmbient.liftCone_descendCone]
      exact hc'Col
  · intro hC
    refine ⟨inferInstance, hC.isRegular, fun {K} hKs hK d ↦ ?_⟩
    let : FunctorToTypes.Small.{u} K := hKs
    let K₀ := (SSet.uliftFunctor.{max u v, u}).obj (FunctorToTypes.shrink.{u} K)
    let : FunctorToTypes.Small.{u} K₀ := small_shrinkAmbient.{u, v} K
    let e : L.obj K₀ ≅ K := shrinkToAmbientIso.{u, v} K
    have hK₀ : IsKappaFiltered K₀ κ :=
      (isKappaFiltered_iff_shared _ _).2
        ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K₀ κ).1
          ((LeanFormalizations.Quasicategories.isKappaFiltered_iff_of_iso e κ).2
            ((isKappaFiltered_iff_shared _ _).1 hK)))
    let d₀ : K₀ ⟶ C := ff.preimage (e.hom ≫ d)
    obtain ⟨c₀, hc₀Base, hc₀Col⟩ := hC.exists_colimit hK₀ d₀
    let c : simplicialRightCone K ⟶ L.obj C :=
      simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 Δ[0]) ≫ IndAmbient.liftCone.{max u v, max u v + 1} c₀
    refine ⟨c, ?_, ?_⟩
    · dsimp only [c]
      change simplicialJoinInl K Δ[0] ≫ simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 Δ[0]) ≫
        IndAmbient.liftCone.{max u v, max u v + 1} c₀ = d
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
      change e.inv ≫ simplicialRightConeDiagram.app (L.obj K₀) ≫
        IndAmbient.liftCone.{max u v, max u v + 1} c₀ = d
      rw [IndAmbient.liftCone_diagram, hc₀Base, ff.map_preimage, Iso.inv_hom_id_assoc]
    · have hc₀Lift : IsColimitDiagram (IndAmbient.liftCone.{max u v, max u v + 1} c₀) :=
        (IndAmbient.isColimitDiagram_liftCone_iff c₀).2 hc₀Col
      exact (isColimitDiagram_precomp_iso_iff e.symm (IndAmbient.liftCone c₀)).2 hc₀Lift

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_pullback_liftCone_iff {K B E : SSet.{v}} (p : E ⟶ B)
    (c : simplicialRightCone K ⟶ B) {E' : SSet.{max v w}}
    (p' : E' ⟶ (SSet.uliftFunctor.{w, v}).obj B) (e : (SSet.uliftFunctor.{w, v}).obj E ≅ E')
    (he : e.hom ≫ p' = (SSet.uliftFunctor.{w, v}).map p) :
    simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd p' (IndAmbient.liftCone.{v, w} c))
        (simplicialRightConeDiagram.app ((SSet.uliftFunctor.{w, v}).obj K))) ↔
      simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd p c) (simplicialRightConeDiagram.app K)) := by
  let F := SSet.uliftFunctor.{w, v}
  let j := simplicialRightConeDiagram.app K
  let j' := simplicialRightConeDiagram.app (F.obj K)
  let a := uliftJoinStdIso.{v, w} K ⦋0⦌
  let q := IndAmbient.liftCone.{v, w} c
  let : PreservesLimitsOfShape WalkingCospan F := by
    unfold F SSet.uliftFunctor
    infer_instance
  have hq : F.map c ≫ 𝟙 _ = a.hom ≫ q := by
    unfold q IndAmbient.liftCone
    change F.map c ≫ 𝟙 _ = a.hom ≫ a.inv ≫ F.map c
    simp only [Iso.hom_inv_id_assoc, Category.comp_id]
  let h₀ := ((IsPullback.of_hasPullback p c).map F).of_iso
    (Iso.refl _) e a (Iso.refl (F.obj B)) (Category.id_comp _).symm (Category.id_comp _).symm
    ((Category.comp_id _).trans he.symm) hq
  have hs : F.map (pullback.snd p c) ≫ a.hom = h₀.isoPullback.hom ≫ pullback.snd p' q :=
    h₀.isoPullback_hom_snd.symm
  have hj : F.map j ≫ a.hom = (Iso.refl (F.obj K)).hom ≫ j' :=
    (uliftJoinStdIso_inl K ⦋0⦌).trans (Category.id_comp j').symm
  let h₁ := ((IsPullback.of_hasPullback (pullback.snd p c) j).map F).of_iso
    (Iso.refl _) h₀.isoPullback (Iso.refl (F.obj K)) a (Category.id_comp _).symm
    (Category.id_comp _).symm hs hj
  have hEq : h₁.isoPullback.hom ≫ pullback.fst (pullback.snd p' q) j' =
      F.map (pullback.fst (pullback.snd p c) j) ≫ h₀.isoPullback.hom :=
    h₁.isoPullback_hom_fst
  have h1 := simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso
    h₁.isoPullback.hom (pullback.fst (pullback.snd p' q) j')
  have h2 := simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso
    (F.map (pullback.fst (pullback.snd p c) j)) h₀.isoPullback.hom
  exact h1.symm.trans ((hEq ▸ h2).trans
    (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{v, w} _))

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_pullback_precomp_iso_iff {K L C E : SSet.{v}} (p : E ⟶ C)
    (e : K ≅ L) (c : simplicialRightCone L ⟶ C) :
    simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd p (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Δ[0]) ≫ c))
        (simplicialRightConeDiagram.app K)) ↔
      simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd p c) (simplicialRightConeDiagram.app L)) := by
  let a : simplicialRightCone K ≅ simplicialRightCone L :=
    simplicialJoinBifunctor.mapIso (e.prod (Iso.refl Δ[0]))
  let jK := simplicialRightConeDiagram.app K
  let jL := simplicialRightConeDiagram.app L
  have ha : a.hom ≫ c = simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Δ[0]) ≫ c := rfl
  let h₀ := (IsPullback.of_hasPullback p (a.hom ≫ c)).of_iso
    (Iso.refl _) (Iso.refl _) a (Iso.refl _)
    (Category.id_comp _).symm (Category.id_comp _).symm (Category.comp_id _) (Category.comp_id _)
  have hs : pullback.snd p (a.hom ≫ c) ≫ a.hom = h₀.isoPullback.hom ≫ pullback.snd p c :=
    h₀.isoPullback_hom_snd.symm
  have hj : jK ≫ a.hom = e.hom ≫ jL := simplicialJoinInl_naturality e.hom (𝟙 Δ[0])
  let h₁ := (IsPullback.of_hasPullback (pullback.snd p (a.hom ≫ c)) jK).of_iso
    (Iso.refl _) h₀.isoPullback e a (Category.id_comp _).symm (Category.id_comp _).symm hs hj
  have hEq : h₁.isoPullback.hom ≫ pullback.fst (pullback.snd p c) jL =
      pullback.fst (pullback.snd p (a.hom ≫ c)) jK ≫ h₀.isoPullback.hom :=
    h₁.isoPullback_hom_fst
  have h1 := simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso
    (pullback.fst (pullback.snd p (a.hom ≫ c)) jK) h₀.isoPullback.hom
  have h2 := simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso
    h₁.isoPullback.hom (pullback.fst (pullback.snd p c) jL)
  exact h1.symm.trans (hEq ▸ h2)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- `κ`-compactness is invariant under the one-step universe lift. -/
theorem isKappaCompactObject_ulift_iff (C : SSet.{max u v}) [C.Quasicategory]
    (κ : Cardinal.{w}) (x : C _⦋0⦌) :
    IsKappaCompactObject.{max u v + 1, w, u} κ
      (C := (SSet.uliftFunctor.{max u v + 1, max u v}).obj C) (ULift.up x) ↔
      IsKappaCompactObject.{max u v, w, u} κ x := by
  let L := SSet.uliftFunctor.{max u v + 1, max u v}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  constructor
  · rintro ⟨hFiltL, hCompL⟩
    refine ⟨(hasSmallKappaFilteredColimits_ulift_iff_local.{u, v, w} C κ).1 hFiltL, ?_⟩
    intro K hKs hK c hc
    let : FunctorToTypes.Small.{u} K := hKs
    let : FunctorToTypes.Small.{u} (L.obj K) := IndAmbient.small_lift.{max u v, max u v + 1, u} K
    have hKL : IsKappaFiltered (L.obj K) κ :=
      (isKappaFiltered_iff_shared _ _).2
        ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K κ).2
          ((isKappaFiltered_iff_shared _ _).1 hK))
    have hcL : IsColimitDiagram (IndAmbient.liftCone.{max u v, max u v + 1} c) :=
      (IndAmbient.isColimitDiagram_liftCone_iff c).2 hc
    have hCompLift : IsColimitDiagram (compactTestCone (C := L.obj C) (ULift.up x)
        (IndAmbient.liftCone.{max u v, max u v + 1} c)) :=
      hCompL (K := L.obj K) hKL (IndAmbient.liftCone.{max u v, max u v + 1} c) hcL
    have hG := (isColimitDiagram_compactTestCone_iff (C := L.obj C) (ULift.up x)
      (IndAmbient.liftCone.{max u v, max u v + 1} c)).1 hCompLift
    rw [isColimitDiagram_compactTestCone_iff]
    exact (geometric_pullback_liftCone_iff
      (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{max u v}) ⟶ C)) c
      (simplicialUndercategoryProjection (SSet.const (ULift.up x) : (Δ[0] : SSet.{max u v + 1}) ⟶ L.obj C))
      (liftPointSliceIso x) (liftPointSliceIso_projection x)).1 hG
  · rintro ⟨hFilt, hComp⟩
    refine ⟨(hasSmallKappaFilteredColimits_ulift_iff_local.{u, v, w} C κ).2 hFilt, ?_⟩
    intro K hKs hK c hc
    let : FunctorToTypes.Small.{u} K := hKs
    let K₀ := (SSet.uliftFunctor.{max u v, u}).obj (FunctorToTypes.shrink.{u} K)
    let : FunctorToTypes.Small.{u} K₀ := small_shrinkAmbient.{u, v} K
    let e : L.obj K₀ ≅ K := shrinkToAmbientIso.{u, v} K
    have hK₀ : IsKappaFiltered K₀ κ :=
      (isKappaFiltered_iff_shared _ _).2
        ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K₀ κ).1
          ((LeanFormalizations.Quasicategories.isKappaFiltered_iff_of_iso e κ).2
            ((isKappaFiltered_iff_shared _ _).1 hK)))
    let c' : simplicialRightCone (L.obj K₀) ⟶ L.obj C :=
      simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Δ[0]) ≫ c
    let c₀ : simplicialRightCone K₀ ⟶ C := IndAmbient.descendCone.{max u v, max u v + 1} c'
    have hc₀ : IsColimitDiagram c₀ := by
      rw [← IndAmbient.isColimitDiagram_liftCone_iff.{max u v, max u v + 1},
        IndAmbient.liftCone_descendCone]
      exact (isColimitDiagram_precomp_iso_iff e c).2 hc
    have hG₀ := (isColimitDiagram_compactTestCone_iff x c₀).1 (hComp hK₀ c₀ hc₀)
    have hG' := (geometric_pullback_liftCone_iff
      (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{max u v}) ⟶ C)) c₀
      (simplicialUndercategoryProjection (SSet.const (ULift.up x) : (Δ[0] : SSet.{max u v + 1}) ⟶ L.obj C))
      (liftPointSliceIso x) (liftPointSliceIso_projection x)).2 hG₀
    rw [IndAmbient.liftCone_descendCone] at hG'
    rw [isColimitDiagram_compactTestCone_iff]
    exact (geometric_pullback_precomp_iso_iff _ e c).1 hG'

private theorem homotopyCategory_ulift_iso_iff {C : SSet.{v}} [C.Quasicategory]
    (x y : C _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (X := (SSet.uliftFunctor.{w, v}).obj C) (ULift.up x) ≅
      HomotopyCategory.mk (X := (SSet.uliftFunctor.{w, v}).obj C) (ULift.up y)) ↔
      Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  let L := SSet.uliftFunctor.{w, v}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  constructor
  · rintro ⟨i⟩
    obtain ⟨e, he⟩ := homMk_surjective i.hom
    have hIso : IsIso (HomotopyCategory.homMk e) := he.symm ▸ inferInstance
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 hIso
    let e₀ : C.Edge x y :=
      Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)
    have hInv₀ : Nonempty e₀.InvStruct :=
      ⟨⟨Edge.mk I.inv.edge.down (congrArg ULift.down I.inv.src_eq) (congrArg ULift.down I.inv.tgt_eq),
        Edge.CompStruct.mk I.homInvId.simplex.down (congrArg ULift.down I.homInvId.d₂)
          (congrArg ULift.down I.homInvId.d₀) (congrArg ULift.down I.homInvId.d₁),
        Edge.CompStruct.mk I.invHomId.simplex.down (congrArg ULift.down I.invHomId.d₂)
          (congrArg ULift.down I.invHomId.d₀) (congrArg ULift.down I.invHomId.d₁)⟩⟩
    have : IsIso (HomotopyCategory.homMk e₀) := (isIso_homMk_iff_nonempty_invStruct e₀).2 hInv₀
    exact ⟨asIso (HomotopyCategory.homMk e₀)⟩
  · rintro ⟨i⟩
    obtain ⟨e, he⟩ := homMk_surjective i.hom
    have hIso : IsIso (HomotopyCategory.homMk e) := he.symm ▸ inferInstance
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 hIso
    let e' : (L.obj C).Edge (ULift.up x) (ULift.up y) :=
      Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)
    have hInv' : Nonempty e'.InvStruct :=
      ⟨⟨Edge.mk (ULift.up I.inv.edge) (congrArg ULift.up I.inv.src_eq) (congrArg ULift.up I.inv.tgt_eq),
        Edge.CompStruct.mk (ULift.up I.homInvId.simplex) (congrArg ULift.up I.homInvId.d₂)
          (congrArg ULift.up I.homInvId.d₀) (congrArg ULift.up I.homInvId.d₁),
        Edge.CompStruct.mk (ULift.up I.invHomId.simplex) (congrArg ULift.up I.invHomId.d₂)
          (congrArg ULift.up I.invHomId.d₀) (congrArg ULift.up I.invHomId.d₁)⟩⟩
    have : IsIso (HomotopyCategory.homMk e') := (isIso_homMk_iff_nonempty_invStruct e').2 hInv'
    exact ⟨asIso (HomotopyCategory.homMk e')⟩

set_option backward.isDefEq.respectTransparency false in
/-- `κ`-accessibility is invariant under the one-step universe lift. -/
theorem isKappaAccessibleQuasicategory_ulift_iff (C : SSet.{max u v}) [C.Quasicategory]
    (κ : Cardinal.{w}) :
    IsKappaAccessibleQuasicategory.{max u v + 1, w, u}
      ((SSet.uliftFunctor.{max u v + 1, max u v}).obj C) κ ↔
      IsKappaAccessibleQuasicategory.{max u v, w, u} C κ := by
  let L := SSet.uliftFunctor.{max u v + 1, max u v}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{max u v, max u v + 1}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  constructor
  · rintro ⟨hFiltL, B, hBq, hBs, f, hfFF, hfComp, hGen⟩
    let : B.Quasicategory := hBq
    let : FunctorToTypes.Small.{u} B := hBs
    let B₀ := (SSet.uliftFunctor.{max u v, u}).obj (FunctorToTypes.shrink.{u} B)
    let eB : L.obj B₀ ≅ B := shrinkToAmbientIso.{u, v} B
    have hB₀q : B₀.Quasicategory :=
      (quasicategory_ulift_iff B₀).1 (quasicategory_of_iso eB)
    let : B₀.Quasicategory := hB₀q
    let : (L.obj B₀).Quasicategory := (quasicategory_ulift_iff B₀).2 hB₀q
    let f₀ : B₀ ⟶ C := ff.preimage (eB.hom ≫ f)
    have hf₀Eq : L.map f₀ = eB.hom ≫ f := ff.map_preimage _
    have hf₀FF : SimplicialMap.IsFullyFaithful f₀ := by
      rw [← isFullyFaithful_ulift_iff.{max u v, max u v + 1}, hf₀Eq]
      exact isFullyFaithful_comp ((SimplicialMap.isGeometricEquivalence_iff eB.hom).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          (SSet.categoricalEquivalences.of_isIso eB.hom))).1 hfFF
    refine ⟨(hasSmallKappaFilteredColimits_ulift_iff_local.{u, v, w} C κ).1 hFiltL,
      B₀, hB₀q, small_shrinkAmbient.{u, v} B, f₀, hf₀FF, ?_, ?_⟩
    · intro b₀
      have hComp := hfComp (eB.hom.app (op ⦋0⦌) (ULift.up b₀))
      have hEq : f.app (op ⦋0⦌) (eB.hom.app (op ⦋0⦌) (ULift.up b₀)) = ULift.up (f₀.app (op ⦋0⦌) b₀) := by
        change (eB.hom ≫ f).app (op ⦋0⦌) (ULift.up b₀) = (L.map f₀).app (op ⦋0⦌) (ULift.up b₀)
        rw [hf₀Eq]
      rw [hEq] at hComp
      exact (isKappaCompactObject_ulift_iff.{u, v, w} C κ _).1 hComp
    · intro x
      obtain ⟨K, hKs, hK, d, c, hcd, hcol, hIso⟩ := hGen (ULift.up x)
      let : FunctorToTypes.Small.{u} K := hKs
      let K₀ := (SSet.uliftFunctor.{max u v, u}).obj (FunctorToTypes.shrink.{u} K)
      let : FunctorToTypes.Small.{u} K₀ := small_shrinkAmbient.{u, v} K
      let eK : L.obj K₀ ≅ K := shrinkToAmbientIso.{u, v} K
      have hK₀ : IsKappaFiltered K₀ κ :=
        (isKappaFiltered_iff_shared _ _).2
          ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K₀ κ).1
            ((LeanFormalizations.Quasicategories.isKappaFiltered_iff_of_iso eK κ).2
              ((isKappaFiltered_iff_shared _ _).1 hK)))
      let d₀ : K₀ ⟶ B₀ := ff.preimage (eK.hom ≫ d ≫ eB.inv)
      let c' : simplicialRightCone (L.obj K₀) ⟶ L.obj C :=
        simplicialJoinBifunctor.map (eK.hom ×ₘ 𝟙 Δ[0]) ≫ c
      let c₀ : simplicialRightCone K₀ ⟶ C := IndAmbient.descendCone.{max u v, max u v + 1} c'
      refine ⟨K₀, small_shrinkAmbient.{u, v} K, hK₀, d₀, c₀, ?_, ?_, ?_⟩
      · apply ff.map_injective
        change L.map (simplicialRightConeDiagram.app K₀ ≫ c₀) = L.map (d₀ ≫ f₀)
        rw [← IndAmbient.liftCone_diagram, IndAmbient.liftCone_descendCone, Functor.map_comp,
          ff.map_preimage, hf₀Eq]
        dsimp only [c']
        change simplicialJoinInl (L.obj K₀) Δ[0] ≫ simplicialJoinBifunctor.map (eK.hom ×ₘ 𝟙 Δ[0]) ≫ c = _
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
        change eK.hom ≫ simplicialRightConeDiagram.app K ≫ c = _
        rw [hcd]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      · rw [← IndAmbient.isColimitDiagram_liftCone_iff.{max u v, max u v + 1},
          IndAmbient.liftCone_descendCone]
        exact (isColimitDiagram_precomp_iso_iff eK c).2 hcol
      · have hApex : ULift.up (c₀.app (op ⦋0⦌) (simplicialRightConeVertex K₀)) =
            c.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
          have hPt := IndAmbient.liftCone_point.{max u v, max u v + 1} c₀
          rw [IndAmbient.liftCone_descendCone] at hPt
          have hApp := congrArg (fun m : (Δ[0] : SSet.{max u v + 1}) ⟶ L.obj C ↦
            SSet.yonedaEquiv m) hPt
          dsimp only [c'] at hApp
          rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp] at hApp
          exact hApp.symm
        rw [← homotopyCategory_ulift_iso_iff.{max u v, max u v + 1}, hApex]
        exact hIso
  · rintro ⟨hFilt, B, hBq, hBs, f, hfFF, hfComp, hGen⟩
    let : B.Quasicategory := hBq
    let : FunctorToTypes.Small.{u} B := hBs
    refine ⟨(hasSmallKappaFilteredColimits_ulift_iff_local.{u, v, w} C κ).2 hFilt,
      L.obj B, (quasicategory_ulift_iff B).2 hBq, IndAmbient.small_lift.{max u v, max u v + 1, u} B,
      L.map f, (isFullyFaithful_ulift_iff.{max u v, max u v + 1} f).2 hfFF, ?_, ?_⟩
    · intro b
      rcases b with ⟨b⟩
      exact (isKappaCompactObject_ulift_iff.{u, v, w} C κ (f.app (op ⦋0⦌) b)).2 (hfComp b)
    · intro x
      rcases x with ⟨x⟩
      obtain ⟨K, hKs, hK, d, c, hcd, hcol, hIso⟩ := hGen x
      let : FunctorToTypes.Small.{u} K := hKs
      have hKL : IsKappaFiltered (L.obj K) κ :=
        (isKappaFiltered_iff_shared _ _).2
          ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K κ).2
            ((isKappaFiltered_iff_shared _ _).1 hK))
      refine ⟨L.obj K, IndAmbient.small_lift.{max u v, max u v + 1, u} K, hKL,
        L.map d, IndAmbient.liftCone.{max u v, max u v + 1} c, ?_,
        (IndAmbient.isColimitDiagram_liftCone_iff c).2 hcol, ?_⟩
      · rw [IndAmbient.liftCone_diagram, hcd, Functor.map_comp]
      · have hApex : (IndAmbient.liftCone.{max u v, max u v + 1} c).app (op ⦋0⦌)
            (simplicialRightConeVertex (L.obj K)) =
            ULift.up (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
          have hPt := IndAmbient.liftCone_point.{max u v, max u v + 1} c
          exact congrArg (fun m : (Δ[0] : SSet.{max u v + 1}) ⟶ L.obj C ↦ SSet.yonedaEquiv m) hPt
        rw [hApex]
        exact (homotopyCategory_ulift_iso_iff.{max u v, max u v + 1} _ _).2 hIso

/-- Accessibility is invariant under the one-step universe lift. -/
theorem IsAccessibleQuasicategory.ulift_iff (C : SSet.{max u v}) [C.Quasicategory] :
    IsAccessibleQuasicategory.{u, max u v + 1}
      ((SSet.uliftFunctor.{max u v + 1, max u v}).obj C) ↔
      IsAccessibleQuasicategory.{u, max u v} C :=
  and_congr (IsLocallySmallQuasicategory.ulift_iff.{u, v} C)
    (exists_congr fun κ ↦ isKappaAccessibleQuasicategory_ulift_iff.{u, v, u} C κ)

/-- Presentability is invariant under the one-step universe lift. -/
theorem IsPresentableQuasicategory.ulift_iff (C : SSet.{max u v}) [C.Quasicategory] :
    IsPresentableQuasicategory.{u, max u v + 1}
      ((SSet.uliftFunctor.{max u v + 1, max u v}).obj C) ↔
      IsPresentableQuasicategory.{u, max u v} C :=
  and_congr (IsAccessibleQuasicategory.ulift_iff.{u, v} C)
    (admitsSmallColimits_ulift_iff.{u, v} C)

/-! ### Section 4: Slices of small diagrams, and HTT Proposition 5.5.3.10 over a vertex -/

/-- Overcategories inherit `u`-small `κ`-filtered colimits from the ambient quasicategory. -/
theorem hasSmallKappaFilteredColimits_simplicialOvercategory {S C : SSet.{v}} [C.Quasicategory]
    {κ : Cardinal.{w}} (p : S ⟶ C) (hC : HasSmallKappaFilteredColimits.{v, w, u} C κ) :
    HasSmallKappaFilteredColimits.{v, w, u} (simplicialOvercategory p) κ := by
  refine ⟨quasicategory_simplicialOvercategory p, hC.isRegular, fun {K} hKs hK d ↦ ?_⟩
  let : FunctorToTypes.Small.{u} K := hKs
  obtain ⟨c₀, hc₀Base, hc₀Col⟩ := hC.exists_colimit hK (d ≫ simplicialOvercategoryProjection p)
  let z := (simplicialUndercategoryVertexEquiv (d ≫ simplicialOvercategoryProjection p)).symm
    ⟨c₀, hc₀Base⟩
  have hz : IsInfinityColimit (d ≫ simplicialOvercategoryProjection p) z := by
    rw [isInfinityColimit_iff_isColimitDiagram]
    dsimp only [z]
    rw [Equiv.apply_symm_apply]
    exact hc₀Col
  obtain ⟨f, hfBase, hfCol, _⟩ := exists_isColimitDiagram_of_exists_isInfinityColimit_postcomp p d ⟨z, hz⟩
  exact ⟨f, hfBase, hfCol⟩

set_option backward.isDefEq.respectTransparency false in
/-- An object of `simplicialOvercategory p` is `κ`-compact whenever its projection to `C` is
`κ`-compact (the `κ`-compact counterpart of HTT Lemma 5.1.6.7, used in HTT Prop. 5.5.3.10). -/
theorem isKappaCompactObject_simplicialOvercategory {S C : SSet.{v}} [C.Quasicategory]
    {κ : Cardinal.{w}} (hFilt : HasSmallKappaFilteredColimits.{v, w, u} C κ)
    (p : S ⟶ C) (x : (simplicialOvercategory p) _⦋0⦌)
    (hx : IsKappaCompactObject.{v, w, u} κ ((simplicialOvercategoryProjection p).app (op ⦋0⦌) x)) :
    IsKappaCompactObject.{v, w, u} κ x := by
  let Q := simplicialOvercategory p
  let : Q.Quasicategory := quasicategory_simplicialOvercategory p
  let π := simplicialOvercategoryProjection p
  let x₀ : (Δ[0] : SSet.{v}) ⟶ Q := SSet.const x
  let y := π.app (op ⦋0⦌) x
  let D := simplicialUndercategory (x₀ ≫ π)
  let : D.Quasicategory := quasicategory_simplicialUndercategory _
  let ρ := simplicialUndercategoryProjection (x₀ ≫ π)
  let r := overcategoryDiagramTranspose p x₀
  let a := simplicialUndercategoryProjection x₀
  have hρ : leftFibrations ρ :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have ha : leftFibrations a :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  refine ⟨hasSmallKappaFilteredColimits_simplicialOvercategory p hFilt, ?_⟩
  intro K hKs hK c hc
  let : FunctorToTypes.Small.{u} K := hKs
  let i := simplicialRightConeDiagram.app K
  have hc' : IsColimitDiagram (c ≫ π) := by
    obtain ⟨c₀, w, h₀⟩ := hFilt.exists_colimit hK ((i ≫ c) ≫ π)
    let z := (simplicialUndercategoryVertexEquiv ((i ≫ c) ≫ π)).symm ⟨c₀, w⟩
    have hz : IsInfinityColimit ((i ≫ c) ≫ π) z := by
      rw [isInfinityColimit_iff_isColimitDiagram]
      dsimp only [z]
      rw [Equiv.apply_symm_apply]
      exact h₀
    exact (isColimitDiagram_iff_isColimitDiagram_comp_projection p c ⟨z, hz⟩).1 hc
  have hx' : simplicialGeometricWeakEquivalences (pullback.fst (pullback.snd ρ (c ≫ π)) i) := by
    have hEq : (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C) = x₀ ≫ π := (SSet.const_comp x π).symm
    have hComp := (isColimitDiagram_compactTestCone_iff y (c ≫ π)).1 (hx.2 hK (c ≫ π) hc')
    have hGen : ∀ (q : (Δ[0] : SSet.{v}) ⟶ C), q = SSet.const y →
        simplicialGeometricWeakEquivalences
          (pullback.fst (pullback.snd (simplicialUndercategoryProjection q) (c ≫ π)) i) := by
      rintro _ rfl
      exact hComp
    exact hGen (x₀ ≫ π) hEq.symm
  rw [isColimitDiagram_compactTestCone_iff]
  exact fixedSlice_geometric ρ hρ r p (overcategoryDiagramTranspose_projection p x₀) a ha
    (simplicialUndercategoryOvercategoryIso p x₀)
    (simplicialUndercategoryOvercategoryIso_hom_change p x₀) c hx'

private theorem small_nonDegenerate_of_small {X : SSet.{v}} (hX : FunctorToTypes.Small.{u} X) :
    Small.{u} X.N := by
  let _ : ∀ n : ℕ, Small.{u} (X _⦋n⦌) := fun n ↦ hX (op ⦋n⦌)
  apply small_of_injective (f := fun s : X.N ↦ (⟨s.dim, s.simplex⟩ : Σ n : ℕ, X _⦋n⦌))
  intro s₁ s₂ h
  obtain ⟨n₁, x₁, rfl⟩ := s₁.mk_surjective
  obtain ⟨n₂, x₂, rfl⟩ := s₂.mk_surjective
  have hn : n₁ = n₂ := congrArg Sigma.fst h
  subst hn
  have hx : x₁.val = x₂.val := eq_of_heq (Sigma.mk.inj h).2
  congr 1

private theorem small_of_isKappaSmall {X : SSet.{v}} {κ : Cardinal.{u}}
    (hX : LeanFormalizations.Quasicategories.IsKappaSmall X κ) :
    FunctorToTypes.Small.{u} X := by
  have hN : Small.{u} X.N := hX.small
  intro d
  rcases d with ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    let _ : Small.{u} (Σ s : X.N, (⦋n⦌ ⟶ ⦋s.dim⦌)) := small_sigma _
    apply small_of_surjective
      (f := fun pair : Σ s : X.N, (⦋n⦌ ⟶ ⦋s.dim⦌) ↦ X.map pair.2.op pair.1.simplex)
    intro x
    obtain ⟨m, f, _, ⟨a, ha⟩, hfx⟩ := X.exists_nonDegenerate x
    exact ⟨⟨SSet.N.mk a ha, f⟩, hfx.symm⟩

private theorem isKappaSmall_of_small_of_lt {X : SSet.{v}} [Small.{u} X.N]
    {τ : Cardinal.{u}} (hτ : Cardinal.mk (Shrink.{u} X.N) < τ) :
    LeanFormalizations.Quasicategories.IsKappaSmall X τ := by
  change Cardinal.lift.{u} (Cardinal.mk X.N) < Cardinal.lift.{v} τ
  have hEq : Cardinal.lift.{u} (Cardinal.mk X.N) = Cardinal.lift.{v} (Cardinal.mk (Shrink.{u} X.N)) :=
    Cardinal.lift_mk_eq'.2 ⟨equivShrink.{u} X.N⟩
  rw [hEq]
  exact Cardinal.lift_lt.2 hτ

private theorem isIso_homMk_of_kanComplex {Z : SSet.{v}} [Z.KanComplex] (e : Z _⦋1⦌) :
    IsIso (HomotopyCategory.homMk (Edge.mk' e)) := by
  obtain ⟨g, hg⟩ := (bijective_comp_equivalenceCore_ι Z Z).2 (𝟙 Z)
  have hmem : e ∈ (SSet.equivalenceCore Z).obj (op ⦋1⦌) := by
    have h1 := congrArg (fun f ↦ f.app (op ⦋1⦌) e) hg
    change (g.app (op ⦋1⦌) e).1 = e at h1
    rw [← h1]
    exact (g.app (op ⦋1⦌) e).2
  exact (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk
    (Edge.mk' e)).mp hmem

private theorem areHomotopic_of_homotopy_kan {A X : SSet.{v}} [X.KanComplex]
    {f g : A ⟶ X} (H : SSet.Homotopy f g) : AreHomotopic f g := by
  let e : ((ihom A).obj X) _⦋1⦌ := SSet.yonedaEquiv (curry H.h)
  have he1 : ((ihom A).obj X).δ 1 e = (functorSimplicialSetVertexEquiv A X).symm f := by
    apply (functorSimplicialSetVertexEquiv A X).injective
    rw [Equiv.apply_symm_apply]
    let e0 := stdSimplex.isTerminalObj₀.{v}.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
    change (((Iso.refl A ⊗ᵢ e0) ≪≫ ρ_ A).inv) ≫ uncurry (stdSimplex.δ (1 : Fin 2) ≫ curry H.h) ≫ 𝟙 X = f
    rw [Category.comp_id, uncurry_natural_left, uncurry_curry]
    have h1 : (((Iso.refl A ⊗ᵢ e0) ≪≫ ρ_ A).inv) ≫ (A ◁ stdSimplex.δ (1 : Fin 2)) = ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [ι₀]
      · exact (by
          simp only [ι₀, Category.assoc, CartesianMonoidalCategory.lift_snd,
            CartesianMonoidalCategory.whiskerLeft_snd]
          have hTerm : (((Iso.refl A ⊗ᵢ e0) ≪≫ ρ_ A).inv) ≫ CartesianMonoidalCategory.snd A Δ[0] =
              stdSimplex.isTerminalObj₀.from A := stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [← Category.assoc, hTerm]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
          apply SSet.stdSimplex.objEquiv.injective; ext i; rfl)
    rw [← Category.assoc, h1]
    exact H.h₀
  have he0 : ((ihom A).obj X).δ 0 e = (functorSimplicialSetVertexEquiv A X).symm g := by
    apply (functorSimplicialSetVertexEquiv A X).injective
    rw [Equiv.apply_symm_apply]
    let e0 := stdSimplex.isTerminalObj₀.{v}.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
    change (((Iso.refl A ⊗ᵢ e0) ≪≫ ρ_ A).inv) ≫ uncurry (stdSimplex.δ (0 : Fin 2) ≫ curry H.h) ≫ 𝟙 X = g
    rw [Category.comp_id, uncurry_natural_left, uncurry_curry]
    have h0 : (((Iso.refl A ⊗ᵢ e0) ≪≫ ρ_ A).inv) ≫ (A ◁ stdSimplex.δ (0 : Fin 2)) = ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [ι₁]
      · exact (by
          simp only [ι₁, Category.assoc, CartesianMonoidalCategory.lift_snd,
            CartesianMonoidalCategory.whiskerLeft_snd]
          have hTerm : (((Iso.refl A ⊗ᵢ e0) ≪≫ ρ_ A).inv) ≫ CartesianMonoidalCategory.snd A Δ[0] =
              stdSimplex.isTerminalObj₀.from A := stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [← Category.assoc, hTerm]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
          apply SSet.stdSimplex.objEquiv.injective; ext i; rfl)
    rw [← Category.assoc, h0]
    exact H.h₁
  exact (areHomotopic_iff_exists_equivalenceEdge f g).2
    ⟨e, he1, he0, isIso_homMk_of_kanComplex e⟩

/-- A right fibration over an essentially `u`-small quasicategory whose strict fibers are
essentially `u`-small Kan complexes has an essentially `u`-small total quasicategory
(consequence of HTT Proposition 5.4.1.4). -/
theorem isEssentiallySmallQuasicategory_of_rightFibration {E S : SSet.{v}} [S.Quasicategory]
    {q : E ⟶ S} (hq : IsRightFibration q)
    (hS : IsEssentiallySmallQuasicategory.{u, v} S)
    (hFib : ∀ s : S _⦋0⦌,
      IsEssentiallySmallSpace.{u, v} (pullback q (SSet.const s : (Δ[0] : SSet.{v}) ⟶ S))) :
    IsEssentiallySmallQuasicategory.{u, v} E := by
  obtain ⟨S₀, hS₀s, hS₀q, r, hr⟩ := hS
  let : S₀.Quasicategory := hS₀q
  let : FunctorToTypes.Small.{u} S₀ := hS₀s
  let E' := pullback q r
  let q' := pullback.snd q r
  have hqCart : IsCartesianFibration q := hq.isCartesianFibration
  have hq'Cart : IsCartesianFibration q' :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q r) hqCart
  have hFib' (t : S₀ _⦋0⦌) :
      IsEssentiallySmallSpace.{u, v} (pullback q' (SSet.const t : (Δ[0] : SSet.{v}) ⟶ S₀)) := by
    let a : (Δ[0] : SSet.{v}) ⟶ S₀ := SSet.const t
    have pb := ((IsPullback.of_hasPullback q' a).flip.paste_vert
      (IsPullback.of_hasPullback q r).flip).flip
    have eq : a ≫ r = SSet.const (r.app (op ⦋0⦌) t) := SSet.const_comp t r
    rw [eq] at pb
    exact essentiallySmallSpace_iso pb.isoPullback.symm (hFib (r.app (op ⦋0⦌) t))
  choose K hKs hKk fK hfK using hFib'
  have : Small.{u} S₀.N := small_nonDegenerate_of_small hS₀s
  have : Small.{u} (S₀ _⦋0⦌) := hS₀s (op ⦋0⦌)
  have (t : S₀ _⦋0⦌) : Small.{u} (K t).N := small_nonDegenerate_of_small (hKs t)
  let μ : Cardinal.{u} :=
    max Cardinal.aleph0.{u}
      (max (Cardinal.mk (Shrink.{u} S₀.N))
        (Cardinal.sum fun t : Shrink.{u} (S₀ _⦋0⦌) ↦
          Cardinal.mk (Shrink.{u} (K ((equivShrink.{u} (S₀ _⦋0⦌)).symm t)).N)))
  let τ : Cardinal.{u} := Order.succ μ
  have hτReg : τ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hτAleph : Cardinal.aleph0.{u} < τ := lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ μ)
  have hS₀Small : LeanFormalizations.Quasicategories.IsKappaSmall S₀ τ :=
    isKappaSmall_of_small_of_lt
      (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (Order.lt_succ μ))
  have hBase : ∃ (Q : SSet.{v}) (g : Q ⟶ S₀),
      Q.Quasicategory ∧ LeanFormalizations.Quasicategories.IsKappaSmall Q τ ∧
        SimplicialMap.IsCategoricalEquivalence g :=
    ⟨S₀, 𝟙 S₀, hS₀q, hS₀Small,
      SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (SSet.categoricalEquivalences.id_mem S₀)⟩
  have hFibModel (t : S₀ _⦋0⦌) : ∃ (Q : SSet.{v})
      (g : Q ⟶ pullback q' (SSet.const t : (Δ[0] : SSet.{v}) ⟶ S₀)),
      Q.Quasicategory ∧ LeanFormalizations.Quasicategories.IsKappaSmall Q τ ∧
        SimplicialMap.IsCategoricalEquivalence g := by
    let : (K t).KanComplex := hKk t
    have hFibKan : (pullback q' (SSet.const t : (Δ[0] : SSet.{v}) ⟶ S₀)).KanComplex := by
      have hq'Right : rightFibrations q' :=
        rightFibrations.of_isPullback (IsPullback.of_hasPullback q r)
          ((isRightFibration_iff_rightFibrations q).1 hq)
      have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
      exact LeanFormalizations.Quasicategories.kanComplex_pullback_of_rightFibrations q' hq'Right _
    have hCat : SSet.categoricalEquivalences (fK t) := by
      obtain ⟨g, ⟨hg1⟩, ⟨hg2⟩⟩ := (geometricEquivalence_iff_homotopyInverse (fK t)).1 (hfK t)
      apply (SSet.categoricalEquivalences_iff_exists_inverse (fK t)).2
      exact ⟨g,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_of_homotopy_kan hg1),
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_of_homotopy_kan hg2)⟩
    have hKtSmall : LeanFormalizations.Quasicategories.IsKappaSmall (K t) τ := by
      refine isKappaSmall_of_small_of_lt (lt_of_le_of_lt ?_ (Order.lt_succ μ))
      refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      have hLe := Cardinal.le_sum
        (fun s : Shrink.{u} (S₀ _⦋0⦌) ↦
          Cardinal.mk (Shrink.{u} (K ((equivShrink.{u} (S₀ _⦋0⦌)).symm s)).N))
        (equivShrink.{u} (S₀ _⦋0⦌) t)
      simpa only [Equiv.symm_apply_apply] using hLe
    exact ⟨K t, fK t, inferInstance, hKtSmall,
      SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hCat⟩
  obtain ⟨Q, g, hQq, hQsmall, hg⟩ :=
    exists_smallCategoricalModel_of_cartesianFibration hq'Cart hτReg hτAleph hBase hFibModel
  have hFst : SimplicialMap.IsCategoricalEquivalence (pullback.fst q r) :=
    isCategoricalEquivalence_pullback_fst_of_isCartesianFibration hqCart
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hr)
  exact ⟨Q, small_of_isKappaSmall hQsmall, hQq, g ≫ pullback.fst q r, (hg.comp hFst).categoricalEquivalences⟩

/-- Overcategories of small diagrams in a degreewise small simplicial set are degreewise small. -/
private theorem small_simplicialOvercategory {K C : SSet.{v}} [hK : FunctorToTypes.Small.{u} K]
    [FunctorToTypes.Small.{u} C] (p : K ⟶ C) :
    FunctorToTypes.Small.{u} (simplicialOvercategory p) := by
  have : Small.{u} K.N := small_nonDegenerate_of_small hK
  let τ : Cardinal.{u} := max Cardinal.aleph0 (Order.succ (Cardinal.mk (Shrink.{u} K.N)))
  have hτ : Cardinal.aleph0 ≤ τ := le_max_left _ _
  have hKτ : IsKappaSmall K τ :=
    isKappaSmall_of_small_of_lt ((Order.lt_succ _).trans_le (le_max_right _ _))
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    have hJ : FunctorToTypes.Small.{u} (HigherToposTheory.simplicialJoin (Δ[n] : SSet.{v}) K) :=
      small_of_isKappaSmall (IsKappaSmall.join hτ (hasCardinalLT_of_finite _ τ hτ) hKτ)
    let : ∀ m : ℕ, Small.{u} ((HigherToposTheory.simplicialJoin (Δ[n] : SSet.{v}) K) _⦋m⦌ →
        C _⦋m⦌) := fun m ↦
      let _ : Small.{u} ((HigherToposTheory.simplicialJoin (Δ[n] : SSet.{v}) K) _⦋m⦌) :=
        hJ (op ⦋m⦌)
      let _ : Small.{u} (C _⦋m⦌) := inferInstance
      inferInstance
    apply small_of_injective (f := fun (s : (simplicialOvercategory p) _⦋n⦌) (m : ℕ)
      (z : (HigherToposTheory.simplicialJoin (Δ[n] : SSet.{v}) K) _⦋m⦌) ↦
        (simplicialOvercategoryHomEquiv p Δ[n] (SSet.yonedaEquiv.symm s)).val.app (op ⦋m⦌) z)
    intro s t h
    apply SSet.yonedaEquiv.symm.injective
    apply (simplicialOvercategoryHomEquiv p Δ[n]).injective
    apply Subtype.ext
    apply SSet.hom_ext
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ m => exact ConcreteCategory.hom_ext _ _ fun z ↦ congrFun (congrFun h m) z

/-- Essential smallness of a Kan complex descends along a categorical equivalence. -/
private theorem isEssentiallySmallSpace_of_isCategoricalEquivalence {X Y : SSet.{v}}
    [X.KanComplex] [Y.KanComplex] {f : X ⟶ Y} (hf : SimplicialMap.IsCategoricalEquivalence f)
    (hY : IsEssentiallySmallSpace.{u, v} Y) : IsEssentiallySmallSpace.{u, v} X := by
  obtain ⟨g, hg₁, hg₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1
    hf.categoricalEquivalences
  have hg : SSet.categoricalEquivalences g :=
    (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hg₂, hg₁⟩
  obtain ⟨K, hKs, hKk, h, hh⟩ := hY
  exact ⟨K, hKs, hKk, h ≫ g, simplicialGeometricWeakEquivalences.comp_mem _ _ hh
    (simplicialGeometricWeakEquivalences_of_categoricalEquivalences hg)⟩

/-- The strict fibre of `C_{/p} ⟶ C` over an object `x`, the space of cones over `p` with vertex
`x`, is essentially small if `C` is locally small and `p` is a small diagram. -/
theorem isEssentiallySmallSpace_simplicialOvercategoryFiber {K C : SSet.{v}} [C.Quasicategory]
    (hC : IsLocallySmallQuasicategory.{u, v} C) [hK : FunctorToTypes.Small.{u} K] (p : K ⟶ C)
    (x : C _⦋0⦌) :
    IsEssentiallySmallSpace.{u, v} (simplicialOvercategoryFiber p (SSet.const x)) := by
  -- `E` is the full subcategory on `x` and the values of `p`, and `D` is a small model of it.
  obtain ⟨S, hS, hxS, hpS⟩ : ∃ S : Set (C _⦋0⦌), Small.{u} S ∧ x ∈ S ∧
      ∀ k : K _⦋0⦌, p.app (op ⦋0⦌) k ∈ S :=
    have : Small.{u} (K _⦋0⦌) := hK (op ⦋0⦌)
    ⟨insert x (Set.range (p.app (op ⦋0⦌))), inferInstance, Or.inl rfl, fun k ↦ Or.inr ⟨k, rfl⟩⟩
  let R : ObjectProperty C.HomotopyCategory := fun y ↦ HomotopyCategory.objEquiv y ∈ S
  let E := fullSubcategory C R
  obtain ⟨p₀, rfl⟩ : ∃ p₀ : K ⟶ E.toSSet, p₀ ≫ E.ι = p :=
    ⟨Subcomplex.lift p (range_le_fullSubcategory_of_vertices R p hpS),
      Subcomplex.lift_ι _ _⟩
  obtain ⟨D, hDs, hDq, e, he⟩ :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall C).1 hC S hS
  let : D.Quasicategory := hDq
  let : FunctorToTypes.Small.{u} D := hDs
  let : E.toSSet.Quasicategory := fullSubcategory_quasicategory R
  let x₀ : E.toSSet _⦋0⦌ := ⟨x, (mem_fullSubcategory_obj_zero R _).2 hxS⟩
  obtain ⟨q, hq₁, hq₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse e).1 he
  have hq : SSet.categoricalEquivalences q :=
    (SSet.categoricalEquivalences_iff_exists_inverse q).2 ⟨e, hq₂, hq₁⟩
  -- The fibre over `x` does not change when `C` is replaced by `E`.
  let π := simplicialOvercategoryProjection (p₀ ≫ E.ι)
  let π₀ := simplicialOvercategoryProjection p₀
  let i : (Δ[0] : SSet.{v}) ⟶ E.toSSet := SSet.const x₀
  have sq : IsPullback (simplicialOvercategoryPostcomp p₀ E.ι) π₀ π E.ι :=
    IsPullback.of_iso_pullback
      ⟨simplicialOvercategoryPostcomp_projection p₀ E.ι⟩
      (fullSubcategoryOvercategoryIsoPullback R p₀)
      (fullSubcategoryOvercategoryIsoPullback_hom_fst R p₀) (pullback.lift_snd _ _ _)
  have sq' := ((IsPullback.of_hasPullback π₀ i).flip.paste_vert sq.flip).flip
  have hi : i ≫ E.ι = SSet.const x := SSet.const_comp x₀ E.ι
  rw [hi] at sq'
  refine essentiallySmallSpace_iso sq'.isoPullback ?_
  -- Over `E`, the slice is equivalent to the pullback of the slice of `D`.
  let ρ := simplicialOvercategoryProjection (p₀ ≫ q)
  have hπ₀ := isRightFibration_simplicialOvercategoryProjection p₀
  have hρ := isRightFibration_simplicialOvercategoryProjection (p₀ ≫ q)
  have hρ' : IsRightFibration (pullback.snd ρ q) :=
    (isRightFibration_iff_rightFibrations _).2
      (rightFibrations.of_isPullback (IsPullback.of_hasPullback ρ q)
        ((isRightFibration_iff_rightFibrations ρ).1 hρ))
  let P : simplicialOvercategory p₀ ⟶ pullback ρ q :=
    pullback.lift (simplicialOvercategoryPostcomp p₀ q) π₀
      (simplicialOvercategoryPostcomp_projection p₀ q)
  have hP₂ : P ≫ pullback.snd ρ q = π₀ := pullback.lift_snd _ _ _
  have hP : SimplicialMap.IsCategoricalEquivalence P := by
    apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    refine (SSet.categoricalEquivalences.postcomp_iff _ (pullback.fst ρ q)
      (isCategoricalEquivalence_pullback_fst_of_isCartesianFibration hρ.isCartesianFibration
        (.of_categoricalEquivalences _ hq)).categoricalEquivalences).1 ?_
    rw [pullback.lift_fst]
    exact categoricalEquivalences_simplicialOvercategoryPostcomp p₀ q hq
  have hfib : SimplicialMap.IsCategoricalEquivalence (baseChangeMap hP₂ i) :=
    (List.TFAE.out (cartesianFibrationEquivalence_tfae hπ₀.isCartesianFibration
      hρ'.isCartesianFibration P hP₂ fun f _ ↦
        ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hρ').2 _) 1 2 :
      _ ↔ ∀ s : (Δ[0] : SSet.{v}) ⟶ E.toSSet,
        SimplicialMap.IsCategoricalEquivalence (baseChangeMap hP₂ s)).1 hP i
  have sq'' := ((IsPullback.of_hasPullback (pullback.snd ρ q) i).flip.paste_vert
    (IsPullback.of_hasPullback ρ q).flip).flip
  have hiq : i ≫ q = SSet.const (q.app (op ⦋0⦌) x₀) := SSet.const_comp x₀ q
  rw [hiq] at sq''
  have hKan := kanComplex_simplicialOvercategoryFiber (p₀ ≫ q) (SSet.const (q.app (op ⦋0⦌) x₀))
  have hKan₀ := kanComplex_simplicialOvercategoryFiber p₀ i
  have hKan₁ : (pullback (pullback.snd ρ q) i).KanComplex :=
    have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
    kanComplex_pullback_of_rightFibrations _ ((isRightFibration_iff_rightFibrations _).1 hρ') i
  refine isEssentiallySmallSpace_of_isCategoricalEquivalence hfib
    (essentiallySmallSpace_iso sq''.isoPullback.symm ⟨_, ?_, hKan, 𝟙 _,
      simplicialGeometricWeakEquivalences.id_mem _⟩)
  have := small_simplicialOvercategory.{u} (p₀ ≫ q)
  have : Mono (SSet.const (q.app (op ⦋0⦌) x₀) : (Δ[0] : SSet.{v}) ⟶ D) :=
    stdSimplex.isTerminalObj₀.mono_from _
  exact fun d ↦ small_of_injective (f := (pullback.fst ρ (SSet.const (q.app (op ⦋0⦌) x₀))).app d)
    (injective_of_mono _)

/-- Local `u`-smallness passes to overcategories of `u`-small diagrams. -/
theorem isLocallySmallQuasicategory_simplicialOvercategory_of_small {K C : SSet.{v}}
    [C.Quasicategory] (hC : IsLocallySmallQuasicategory.{u, v} C) [FunctorToTypes.Small.{u} K]
    (p : K ⟶ C) : IsLocallySmallQuasicategory.{u, v} (simplicialOvercategory p) := by
  let Q := simplicialOvercategory p
  let : Q.Quasicategory := quasicategory_simplicialOvercategory p
  let π := simplicialOvercategoryProjection p
  intro x y
  let T : Set (C _⦋0⦌) := {π.app (op ⦋0⦌) x, π.app (op ⦋0⦌) y}
  let : Finite T := (Set.finite_singleton _).insert _
  let P : ObjectProperty C.HomotopyCategory := fun a ↦ HomotopyCategory.objEquiv a ∈ T
  let CT := fullSubcategory C P
  have hCTSmall : IsEssentiallySmallQuasicategory.{u, v} CT.toSSet :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall C).1 hC T inferInstance
  let E := pullback π CT.ι
  let qE := pullback.snd π CT.ι
  have hπRight : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection p
  have hqERight : IsRightFibration qE :=
    (isRightFibration_iff_rightFibrations _).2
      (rightFibrations.of_isPullback (IsPullback.of_hasPullback π CT.ι)
        ((isRightFibration_iff_rightFibrations π).1 hπRight))
  have hESmall : IsEssentiallySmallQuasicategory.{u, v} E := by
    refine isEssentiallySmallQuasicategory_of_rightFibration hqERight hCTSmall (fun s ↦ ?_)
    let a : (Δ[0] : SSet.{v}) ⟶ CT.toSSet := SSet.const s
    have pb := ((IsPullback.of_hasPullback qE a).flip.paste_vert
      (IsPullback.of_hasPullback π CT.ι).flip).flip
    have eq : a ≫ CT.ι = SSet.const (CT.ι.app (op ⦋0⦌) s) := SSet.const_comp s CT.ι
    rw [eq] at pb
    exact essentiallySmallSpace_iso pb.isoPullback.symm
      (isEssentiallySmallSpace_simplicialOvercategoryFiber hC p (CT.ι.app (op ⦋0⦌) s))
  have : InnerFibration qE := hqERight.isCartesianFibration.innerFibration
  have : E.Quasicategory := quasicategory_of_innerFibration qE
  have hxMem : π.app (op ⦋0⦌) x ∈ CT.obj (op ⦋0⦌) :=
    (mem_fullSubcategory_obj_zero P _).2 (by change π.app (op ⦋0⦌) x ∈ T; simp [T])
  have hyMem : π.app (op ⦋0⦌) y ∈ CT.obj (op ⦋0⦌) :=
    (mem_fullSubcategory_obj_zero P _).2 (by change π.app (op ⦋0⦌) y ∈ T; simp [T])
  let x' : E _⦋0⦌ := SSet.yonedaEquiv
    (pullback.lift (SSet.const x) (SSet.const ⟨π.app (op ⦋0⦌) x, hxMem⟩) (by
      rw [SSet.const_comp, SSet.const_comp]; rfl))
  let y' : E _⦋0⦌ := SSet.yonedaEquiv
    (pullback.lift (SSet.const y) (SSet.const ⟨π.app (op ⦋0⦌) y, hyMem⟩) (by
      rw [SSet.const_comp, SSet.const_comp]; rfl))
  have hx' : (pullback.fst π CT.ι).app (op ⦋0⦌) x' = x := by
    change SSet.yonedaEquiv (pullback.lift _ _ _ ≫ pullback.fst π CT.ι) = x
    rw [pullback.lift_fst, SSet.yonedaEquiv_const]
  have hy' : (pullback.fst π CT.ι).app (op ⦋0⦌) y' = y := by
    change SSet.yonedaEquiv (pullback.lift _ _ _ ≫ pullback.fst π CT.ι) = y
    rw [pullback.lift_fst, SSet.yonedaEquiv_const]
  have hMapFF : SimplicialMap.IsFullyFaithful (pullback.fst π CT.ι) := by
    have : InnerFibration π := hπRight.isCartesianFibration.innerFibration
    have hCTFF : SimplicialMap.IsFullyFaithful CT.ι := by
      apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).2
      intro a b
      have : IsIso (rightMappingSpaceMap CT.ι a b) := isIso_bookRightMap_full P a b
      exact hasSimplicialHomotopyInverse_of_isIso _
    exact isFullyFaithful_pullback_fst_of_innerFibration π CT.ι hCTFF
  have hInv := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).1
    hMapFF x' y'
  let : (rightMappingSpace x' y').KanComplex := rightMappingSpace_kanComplex x' y'
  let : (rightMappingSpace ((pullback.fst π CT.ι).app (op ⦋0⦌) x')
      ((pullback.fst π CT.ι).app (op ⦋0⦌) y')).KanComplex := rightMappingSpace_kanComplex _ _
  have hSmallFst := isEssentiallySmallSpace_of_homotopyInverse
    (rightMappingSpaceMap (pullback.fst π CT.ι) x' y') hInv
    (essentiallySmall_rightMappingSpace hESmall x' y')
  rw [hx', hy'] at hSmallFst
  exact hSmallFst

private theorem small_standardPoint : FunctorToTypes.Small.{u} (Δ[0] : SSet.{v}) := fun _ ↦
  small_of_injective SSet.stdSimplex.objEquiv.injective

/-- Local `u`-smallness passes to vertex overcategories `simplicialOvercategory p`. -/
theorem isLocallySmallQuasicategory_simplicialOvercategory {C : SSet.{v}} [C.Quasicategory]
    (hC : IsLocallySmallQuasicategory.{u, v} C) (p : (Δ[0] : SSet.{v}) ⟶ C) :
    IsLocallySmallQuasicategory.{u, v} (simplicialOvercategory p) :=
  have := small_standardPoint.{u, v}
  isLocallySmallQuasicategory_simplicialOvercategory_of_small hC p

private theorem exists_isIso_lift_of_isRightFibration {E C : SSet.{v}} [C.Quasicategory]
    {π : E ⟶ C} (hπ : IsRightFibration π) {a : C _⦋0⦌} {x : E _⦋0⦌}
    (i : HomotopyCategory.mk a ≅ HomotopyCategory.mk (π.app (op ⦋0⦌) x)) :
    ∃ w : E _⦋0⦌, π.app (op ⦋0⦌) w = a ∧
      Nonempty (HomotopyCategory.mk w ≅ HomotopyCategory.mk x) := by
  have hCartAndAll := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge π).1 hπ
  have : InnerFibration π := hCartAndAll.1.innerFibration
  have : E.Quasicategory := quasicategory_of_innerFibration π
  obtain ⟨eEdge, heEdge⟩ := homMk_surjective i.hom
  have hIsoBase : IsIso (HomotopyCategory.homMk eEdge) := heEdge.symm ▸ inferInstance
  let e : C _⦋1⦌ := eEdge.edge
  have he1 : C.δ 1 e = a := eEdge.src_eq
  have he0 : C.δ 0 e = π.app (op ⦋0⦌) x := eEdge.tgt_eq
  let f : (Δ[1] : SSet.{v}) ⟶ C := SSet.yonedaEquiv.symm e
  have hf0 : SSet.const x ≫ π = stdSimplex.δ (0 : Fin 2) ≫ f := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
    exact he0.symm
  obtain ⟨f', hf'0, hf'π, hCartF'⟩ := hCartAndAll.1.2 f (SSet.const x) hf0
  let e' : E _⦋1⦌ := SSet.yonedaEquiv f'
  have hπe' : π.app (op ⦋1⦌) e' = e := by
    have h := congrArg SSet.yonedaEquiv hf'π
    rw [SSet.yonedaEquiv_comp] at h
    exact h.trans (Equiv.apply_symm_apply _ e)
  have he'0 : E.δ 0 e' = x := by
    have h := congrArg SSet.yonedaEquiv hf'0
    rw [SSet.yonedaEquiv_const, SSet.stdSimplex.yonedaEquiv_δ_comp] at h
    exact h
  let w : E _⦋0⦌ := E.δ 1 e'
  have hπw : π.app (op ⦋0⦌) w = a := by
    have hnat := ConcreteCategory.congr_hom (π.naturality (SimplexCategory.δ (1 : Fin 2)).op) e'
    have hnat' : π.app (op ⦋0⦌) (E.δ 1 e') = C.δ 1 (π.app (op ⦋1⦌) e') := hnat
    exact hnat'.trans ((congrArg (C.δ 1) hπe').trans he1)
  have hIsoE' : IsIso (HomotopyCategory.homMk (Edge.mk e' rfl he'0)) := by
    apply (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map π (Edge.mk e' rfl he'0)).2
    refine ⟨?_, ?_⟩
    · have hCartShared := (isCartesianEdge_iff_shared π f').1 hCartF'
      have hMapEq : SSet.yonedaEquiv.symm (Edge.mk e' rfl he'0).edge = f' :=
        Equiv.symm_apply_apply SSet.yonedaEquiv f'
      exact (isPCartesianEdge_iff_shared π _).2 (hMapEq.symm ▸ hCartShared)
    · have hMapEdge : ∀ (w' : C _⦋0⦌) (hw' : w' = a) (ed : C.Edge w' (π.app (op ⦋0⦌) x)),
          ed.edge = e → IsIso (HomotopyCategory.homMk ed) := by
        rintro _ rfl ed hed
        have hedEq : ed = eEdge := by ext; exact hed
        rw [hedEq]
        exact hIsoBase
      exact hMapEdge (π.app (op ⦋0⦌) w) hπw ((Edge.mk e' rfl he'0).map π) hπe'
  exact ⟨w, hπw, ⟨asIso (HomotopyCategory.homMk (Edge.mk e' rfl he'0))⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem nonempty_iso_homotopyCategory_of_areHomotopic {A B : SSet.{v}} [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) (a : A _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) a) ≅ HomotopyCategory.mk (g.app (op ⦋0⦌) a)) := by
  have hPt : AreHomotopic ((SSet.const (X := Δ[0]) a) ≫ f) ((SSet.const (X := Δ[0]) a) ≫ g) :=
    h.comp_left (SSet.const (X := Δ[0]) a)
  obtain ⟨e, he1, he0, hIso⟩ := (areHomotopic_iff_exists_equivalenceEdge _ _).1 hPt
  let F0 := (ihom (Δ[0] : SSet.{v})).obj B
  let ev : F0 ⟶ B :=
    CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from F0) (𝟙 F0) ≫ (ihom.ev Δ[0]).app B
  let eI : F0 _⦋1⦌ := e
  let e' : B _⦋1⦌ := ev.app (op ⦋1⦌) eI
  have hEvPt (k : (Δ[0] : SSet.{v}) ⟶ B) :
      ev.app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv (Δ[0] : SSet.{v}) B).symm k) =
        SSet.yonedaEquiv k := by
    let v : (Δ[0] : SSet.{v}) ⟶ F0 :=
      SSet.yonedaEquiv.symm ((functorSimplicialSetVertexEquiv (Δ[0] : SSet.{v}) B).symm k)
    let e0 := stdSimplex.isTerminalObj₀.{v}.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
    have hv : (((Iso.refl (Δ[0] : SSet.{v}) ⊗ᵢ e0) ≪≫ ρ_ (Δ[0] : SSet.{v})).inv) ≫ uncurry v = k := by
      have h0 := (functorSimplicialSetVertexEquiv (Δ[0] : SSet.{v}) B).apply_symm_apply k
      change (((Iso.refl (Δ[0] : SSet.{v}) ⊗ᵢ e0) ≪≫ ρ_ (Δ[0] : SSet.{v})).inv) ≫
        uncurry v ≫ 𝟙 B = k at h0
      rwa [Category.comp_id] at h0
    have hComp : v ≫ ev = k := by
      have h1 : v ≫ CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from F0) (𝟙 F0) =
          (((Iso.refl (Δ[0] : SSet.{v}) ⊗ᵢ e0) ≪≫ ρ_ (Δ[0] : SSet.{v})).inv) ≫ (Δ[0] ◁ v) := by
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id,
            CartesianMonoidalCategory.whiskerLeft_snd]
          have hSnd : (((Iso.refl (Δ[0] : SSet.{v}) ⊗ᵢ e0) ≪≫ ρ_ (Δ[0] : SSet.{v})).inv) ≫
              CartesianMonoidalCategory.snd (Δ[0] : SSet.{v}) Δ[0] = 𝟙 (Δ[0] : SSet.{v}) :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [← Category.assoc, hSnd, Category.id_comp]
      rw [← Category.assoc, h1, Category.assoc, ← uncurry_eq, hv]
    have h2 := congrArg SSet.yonedaEquiv hComp
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
    exact h2
  have hnat1 : B.δ 1 e' = ev.app (op ⦋0⦌) (F0.δ 1 eI) :=
    (ConcreteCategory.congr_hom (ev.naturality (SimplexCategory.δ (1 : Fin 2)).op) eI).symm
  have hnat0 : B.δ 0 e' = ev.app (op ⦋0⦌) (F0.δ 0 eI) :=
    (ConcreteCategory.congr_hom (ev.naturality (SimplexCategory.δ (0 : Fin 2)).op) eI).symm
  have h1 : B.δ 1 e' = f.app (op ⦋0⦌) a := by
    rw [hnat1]
    have he1' : F0.δ 1 eI =
        (functorSimplicialSetVertexEquiv (Δ[0] : SSet.{v}) B).symm (SSet.const a ≫ f) := he1
    rw [he1', hEvPt, SSet.const_comp, SSet.yonedaEquiv_const]
  have h0 : B.δ 0 e' = g.app (op ⦋0⦌) a := by
    rw [hnat0]
    have he0' : F0.δ 0 eI =
        (functorSimplicialSetVertexEquiv (Δ[0] : SSet.{v}) B).symm (SSet.const a ≫ g) := he0
    rw [he0', hEvPt, SSet.const_comp, SSet.yonedaEquiv_const]
  have : F0.Quasicategory := quasicategory_ihom _ _
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct (Edge.mk' eI)).1 hIso
  have hInv : Nonempty (Edge.mk e' h1 h0).InvStruct := by
    have hMap := I.map ev
    exact ⟨⟨Edge.mk hMap.inv.edge (hMap.inv.src_eq.trans (hnat0.symm.trans h0))
        (hMap.inv.tgt_eq.trans (hnat1.symm.trans h1)),
      Edge.CompStruct.mk hMap.homInvId.simplex hMap.homInvId.d₂ hMap.homInvId.d₀
        (hMap.homInvId.d₁.trans (congrArg (fun v ↦ (Edge.id v).edge) (hnat1.symm.trans h1))),
      Edge.CompStruct.mk hMap.invHomId.simplex hMap.invHomId.d₂ hMap.invHomId.d₀
        (hMap.invHomId.d₁.trans (congrArg (fun v ↦ (Edge.id v).edge) (hnat0.symm.trans h0)))⟩⟩
  have : IsIso (HomotopyCategory.homMk (Edge.mk e' h1 h0)) :=
    (isIso_homMk_iff_nonempty_invStruct (Edge.mk e' h1 h0)).2 hInv
  exact ⟨asIso (HomotopyCategory.homMk (Edge.mk e' h1 h0))⟩

/-- Overcategories of small diagrams in a locally small `κ`-accessible quasicategory are
`κ`-accessible. This is **HTT Corollary 5.4.6.7** with the same regular cardinal and with
accessibility in the form (3) of HTT Proposition 5.4.2.2. -/
theorem isKappaAccessibleQuasicategory_simplicialOvercategory_of_small {K C : SSet.{v}}
    [C.Quasicategory] {κ : Cardinal.{u}} (hLoc : IsLocallySmallQuasicategory.{u, v} C)
    (hAcc : IsKappaAccessibleQuasicategory.{v, u, u} C κ) [FunctorToTypes.Small.{u} K]
    (p : K ⟶ C) :
    IsKappaAccessibleQuasicategory.{v, u, u} (simplicialOvercategory p) κ := by
  let Q := simplicialOvercategory p
  let : Q.Quasicategory := quasicategory_simplicialOvercategory p
  let π := simplicialOvercategoryProjection p
  obtain ⟨hFilt, B, hBq, hBs, f, hfFF, hfComp, hGen⟩ := hAcc
  let : B.Quasicategory := hBq
  let : FunctorToTypes.Small.{u} B := hBs
  have hπRight : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection p
  have : InnerFibration π := hπRight.isCartesianFibration.innerFibration
  let EB := pullback π f
  let qB := pullback.snd π f
  let gB := pullback.fst π f
  have hqBRight : IsRightFibration qB :=
    (isRightFibration_iff_rightFibrations _).2
      (rightFibrations.of_isPullback (IsPullback.of_hasPullback π f)
        ((isRightFibration_iff_rightFibrations π).1 hπRight))
  have : InnerFibration qB := hqBRight.isCartesianFibration.innerFibration
  have : EB.Quasicategory := quasicategory_of_innerFibration qB
  have hBSmall : IsEssentiallySmallQuasicategory.{u, v} B :=
    ⟨B, hBs, hBq, 𝟙 B, SSet.categoricalEquivalences.id_mem B⟩
  have hEBSmall : IsEssentiallySmallQuasicategory.{u, v} EB := by
    refine isEssentiallySmallQuasicategory_of_rightFibration hqBRight hBSmall (fun b ↦ ?_)
    let a : (Δ[0] : SSet.{v}) ⟶ B := SSet.const b
    have pb := ((IsPullback.of_hasPullback qB a).flip.paste_vert
      (IsPullback.of_hasPullback π f).flip).flip
    have eq : a ≫ f = SSet.const (f.app (op ⦋0⦌) b) := SSet.const_comp b f
    rw [eq] at pb
    exact essentiallySmallSpace_iso pb.isoPullback.symm
      (isEssentiallySmallSpace_simplicialOvercategoryFiber hLoc p (f.app (op ⦋0⦌) b))
  obtain ⟨B', hB's, hB'q, e, he⟩ := hEBSmall
  let : B'.Quasicategory := hB'q
  let : FunctorToTypes.Small.{u} B' := hB's
  let f' : B' ⟶ Q := e ≫ gB
  have hf'FF : SimplicialMap.IsFullyFaithful f' :=
    isFullyFaithful_comp ((SimplicialMap.isGeometricEquivalence_iff e).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he)).1
      (isFullyFaithful_pullback_fst_of_innerFibration π f hfFF)
  refine ⟨hasSmallKappaFilteredColimits_simplicialOvercategory p hFilt,
    B', hB'q, hB's, f', hf'FF, ?_, ?_⟩
  · intro b'
    have hComp : π.app (op ⦋0⦌) (f'.app (op ⦋0⦌) b') =
        f.app (op ⦋0⦌) ((e ≫ qB).app (op ⦋0⦌) b') := by
      change (e ≫ gB ≫ π).app (op ⦋0⦌) b' = (e ≫ qB ≫ f).app (op ⦋0⦌) b'
      rw [pullback.condition]
    apply isKappaCompactObject_simplicialOvercategory hFilt p
    rw [hComp]
    exact hfComp ((e ≫ qB).app (op ⦋0⦌) b')
  · intro x
    obtain ⟨K, hKs, hK, d, c, hcd, hcol, ⟨ic⟩⟩ := hGen (π.app (op ⦋0⦌) x)
    let : FunctorToTypes.Small.{u} K := hKs
    obtain ⟨w, hπw, ⟨iw⟩⟩ := exists_isIso_lift_of_isRightFibration hπRight ic
    have hApex : simplicialJoinInr K Δ[0] ≫ c = SSet.const w ≫ π := by
      apply SSet.yonedaEquiv.injective
      change c.app (op ⦋0⦌) (simplicialRightConeVertex K) = SSet.yonedaEquiv (SSet.const w ≫ π)
      rw [SSet.const_comp, SSet.yonedaEquiv_const]
      exact hπw.symm
    let iK := simplicialJoinInr K (Δ[0] : SSet.{v})
    have hiK : MarkedSSet.markedAnodyne (MarkedSSet.sharp.map iK) :=
      MarkedSSet.markedAnodyne_sharp_map_of_rightAnodyne
        (LeanFormalizations.Quasicategories.rightAnodyneExtensions_simplicialJoinInr_point K)
    have hLiftProp : HasLiftingProperty (MarkedSSet.sharp.map iK)
        (MarkedSSet.naturalHom π hπRight.isCartesianFibration) :=
      MarkedSSet.rlp_markedAnodyne_naturalHom hπRight.isCartesianFibration _ hiK
    let top : MarkedSSet.sharp.obj (Δ[0] : SSet.{v}) ⟶
        MarkedSSet.natural π hπRight.isCartesianFibration :=
      ⟨SSet.const w, fun {e} _ ↦
        MarkedSSet.comp_vertex_mem (MarkedSSet.natural π hπRight.isCartesianFibration) e (SSet.const w)⟩
    have hSq : CommSq top (MarkedSSet.sharp.map iK)
        (MarkedSSet.naturalHom π hπRight.isCartesianFibration) (MarkedSSet.sharp.map c) :=
      ⟨MarkedSSet.hom_ext hApex.symm⟩
    obtain ⟨l⟩ := (hLiftProp.sq_hasLift hSq).exists_lift
    let c' : simplicialRightCone K ⟶ Q := l.l.hom
    have hc'π : c' ≫ π = c := congrArg MarkedSSet.Hom.hom l.fac_right
    have hc'Apex : c'.app (op ⦋0⦌) (simplicialRightConeVertex K) = w := by
      have h := congrArg (fun m ↦ SSet.yonedaEquiv m.hom) l.fac_left
      change SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ c') = SSet.yonedaEquiv (SSet.const w) at h
      rw [SSet.yonedaEquiv_const] at h
      exact h
    have hc'Col : IsColimitDiagram c' :=
      isColimitDiagram_of_isColimitDiagram_comp_projection p c' (by
        have hEq : c' ≫ simplicialOvercategoryProjection p = c := hc'π
        exact hEq.symm ▸ hcol)
    let dE : K ⟶ EB := pullback.lift (simplicialRightConeDiagram.app K ≫ c') d (by
      rw [Category.assoc, hc'π, hcd])
    obtain ⟨eInv, _, heInvE⟩ := (SSet.categoricalEquivalences_iff_exists_inverse e).1 he
    let d' : K ⟶ B' := dE ≫ eInv
    have hBaseH : AreHomotopic (simplicialRightConeDiagram.app K ≫ c') (d' ≫ f') := by
      have hInvH : AreHomotopic (𝟙 EB) (eInv ≫ e) :=
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 heInvE).symm
      have h1 : AreHomotopic (dE ≫ 𝟙 EB ≫ gB) (dE ≫ (eInv ≫ e) ≫ gB) :=
        (hInvH.comp_right gB).comp_left dE
      have hFst : dE ≫ gB = simplicialRightConeDiagram.app K ≫ c' := pullback.lift_fst _ _ _
      rw [Category.id_comp, hFst] at h1
      simpa only [Category.assoc, d', f'] using h1
    obtain ⟨c'', hc''Base, hc''Hom⟩ := exists_homotopic_cone_of_base_homotopy c' hBaseH
    obtain ⟨iApex⟩ := nonempty_iso_homotopyCategory_of_areHomotopic hc''Hom (simplicialRightConeVertex K)
    rw [hc'Apex] at iApex
    exact ⟨K, hKs, hK, d', c'', hc''Base, (isColimitDiagram_iff_of_areHomotopic hc''Hom).1 hc'Col,
      ⟨iApex.symm ≪≫ iw⟩⟩

/-- **HTT Proposition 5.5.3.10 (accessibility part) for a vertex `p : Δ[0] ⟶ C`.** -/
theorem isKappaAccessibleQuasicategory_simplicialOvercategory {C : SSet.{v}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hLoc : IsLocallySmallQuasicategory.{u, v} C)
    (hAcc : IsKappaAccessibleQuasicategory.{v, u, u} C κ) (p : (Δ[0] : SSet.{v}) ⟶ C) :
    IsKappaAccessibleQuasicategory.{v, u, u} (simplicialOvercategory p) κ :=
  have := small_standardPoint.{u, v}
  isKappaAccessibleQuasicategory_simplicialOvercategory_of_small hLoc hAcc p

/-- **HTT Proposition 5.5.3.10 for a vertex `p : Δ[0] ⟶ C`.** If `C` is presentable, then
`simplicialOvercategory p` is presentable. -/
theorem IsPresentableQuasicategory.simplicialOvercategory {C : SSet.{v}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, v} C) (p : (Δ[0] : SSet.{v}) ⟶ C) :
    IsPresentableQuasicategory.{u, v} (HigherToposTheory.simplicialOvercategory p) :=
  ⟨⟨isLocallySmallQuasicategory_simplicialOvercategory hC.1.1 p,
    hC.1.2.imp fun _ hκ ↦ isKappaAccessibleQuasicategory_simplicialOvercategory hC.1.1 hκ p⟩,
    admitsSmallColimits_simplicialOvercategory hC.2 p⟩

/-- **HTT Proposition 5.5.3.10 for the arrow-fibration fiber `fixedTargetArrowFiber p`.** -/
theorem IsPresentableQuasicategory.fixedTargetArrowFiber {C : SSet.{v}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, v} C) (p : (Δ[0] : SSet.{v}) ⟶ C) :
    IsPresentableQuasicategory.{u, v} (pullback (arrowEndpoint C 1) p) := by
  let : (HigherToposTheory.simplicialOvercategory p).Quasicategory :=
    quasicategory_simplicialOvercategory p
  let : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let : (pullback (arrowEndpoint C 1) p).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd (arrowEndpoint C 1) p)
  exact (hC.simplicialOvercategory p).of_categoricalEquivalences
    (categoricalEquivalences_overcategoryToFixedTargetArrowFiber p)

/-! ### Section 5: Terminal slice equivalence and presentability recovery -/

/-- Projection from the slice over a final object is a categorical equivalence. -/
theorem categoricalEquivalences_simplicialOvercategoryProjection_of_isFinal
    {C : SSet.{v}} [C.Quasicategory] {t : C _⦋0⦌} (ht : IsFinal C t) :
    SSet.categoricalEquivalences
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{v}) ⟶ C)) := by
  have hTriv := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
  exact SSet.categoricalEquivalence_of_rlp_monomorphisms
    (trivialKanFibrations_eq_rlp_monomorphisms ▸ hTriv)

/-- If `t` is final in `C` and the arrow-fibration fiber `C^{/t}` is presentable, then `C` is
presentable (the final-object step of HTT Proposition 6.1.1.4). -/
theorem isPresentableQuasicategory_of_fixedTargetArrowFiber_isFinal
    {C : SSet.{v}} [C.Quasicategory] {t : C _⦋0⦌} (ht : IsFinal C t)
    (hFiber : IsPresentableQuasicategory.{u, v}
      (pullback (arrowEndpoint C 1) (SSet.const t : (Δ[0] : SSet.{v}) ⟶ C))) :
    IsPresentableQuasicategory.{u, v} C := by
  let p : (Δ[0] : SSet.{v}) ⟶ C := SSet.const t
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let : (pullback (arrowEndpoint C 1) p).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd (arrowEndpoint C 1) p)
  have hOver : IsPresentableQuasicategory.{u, v} (simplicialOvercategory p) :=
    (isPresentableQuasicategory_iff_of_categoricalEquivalences
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber p)).2 hFiber
  exact hOver.of_categoricalEquivalences
    (categoricalEquivalences_simplicialOvercategoryProjection_of_isFinal ht)

end

end HigherToposTheory
