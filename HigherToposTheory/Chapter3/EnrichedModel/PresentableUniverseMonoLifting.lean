module

public import HigherToposTheory.Chapter1.EffectiveUnionLifting
public import HigherToposTheory.Chapter3.EnrichedModel.PresentableUniverseSubobjects
public import HigherToposTheory.Chapter3.EnrichedModel.SharedCoreModelComparison
public import HigherToposTheory.Chapter3.EnrichedModel.SharedCoreMonoFactorization
public import HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementCoreConstruction
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.SetTheory.Cardinal.Cofinality.Basic

/-! # Coherent lifting for monomorphisms in an enlargement with effective unions -/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.PresentableUniverseCore

universe w v u u'

noncomputable section

/-- In a locally `κ`-presentable category, `κ`-filtered colimits preserve
monomorphisms. The presentable strong generator detects monicity, and its
Hom functors carry the colimit to a filtered colimit in types. -/
theorem monomorphisms_stableUnder_cardinalFilteredColimits {A : Type u} [Category.{w} A]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable A κ]
    (K : Type w) [SmallCategory K] [IsCardinalFiltered K κ] :
    (monomorphisms A).IsStableUnderColimitsOfShape K := by
  constructor
  intro X Y cX cY hx hy α hα m hm
  obtain ⟨P, _, hd, hp⟩ :=
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator A κ).mp inferInstance
  apply (hd.isSeparating.mono_iff m).2
  intro U hU a b e
  let H := coyoneda.obj (Opposite.op U)
  let : IsCardinalPresentable U κ := hp U hU
  let := preservesColimitsOfShape_of_isCardinalPresentable U κ K
  let : CategoryTheory.IsFiltered K := isFiltered_of_isCardinalFiltered K κ
  have hComponents (k : K) : Mono ((Functor.whiskerRight α H).app k) := by
    change Mono (H.map (α.app k))
    let : Mono (α.app k) := hα k
    infer_instance
  have : Mono (Functor.whiskerRight α H) := NatTrans.mono_of_mono_app _
  have : Mono (H.map m) := colim.map_mono' (Functor.whiskerRight α H)
    (isColimitOfPreserves H hx) (isColimitOfPreserves H hy) (H.map m) (fun k ↦ by
      change H.map (cX.ι.app k) ≫ H.map m = H.map (α.app k) ≫ H.map (cY.ι.app k)
      rw [← H.map_comp, ← H.map_comp, hm])
  exact ((mono_iff_injective (H.map m)).1 ‹Mono (H.map m)›) e

/-- In a category locally presentable at a lifted rank, monomorphic unions of
chains below that rank suffice for monomorphic unions of all target-small chains. -/
theorem mono_colimit_desc_of_small_chain_colimits
    {A : Type u} [Category.{max w v} A] [HasColimitsOfSize.{max w v, max w v} A]
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hA : letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      IsCardinalLocallyPresentable A (Cardinal.lift.{v, w} κ))
    (hSmall : ∀ (J : Type (max w v)) [PartialOrder J] [Std.Total (α := J) (· ≤ ·)]
      [Nonempty J] (_ : HasCardinalLT J (Cardinal.lift.{v, w} κ)) (F : J ⥤ A) (c : Cocone F),
      (∀ j, Mono (c.ι.app j)) → Mono (colimit.desc F c))
    (J : Type (max w v)) [PartialOrder J] [Std.Total (α := J) (· ≤ ·)] [Nonempty J]
    (F : J ⥤ A) (c : Cocone F) (hc : ∀ j, Mono (c.ι.app j)) :
    Mono (colimit.desc F c) := by
  let κ' := Cardinal.lift.{v, w} κ
  let : Fact κ'.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let : IsCardinalLocallyPresentable A κ' := hA
  by_cases hκ : Order.cof J < κ'
  · obtain ⟨S, hS, hCard⟩ := Order.exists_cof_eq J
    have hSBound : HasCardinalLT S κ' :=
      (hasCardinalLT_iff_cardinal_mk_lt _ _).2 (hCard.trans_lt hκ)
    let : Nonempty S := hS.nonempty.to_subtype
    let : Std.Total (α := S) (· ≤ ·) :=
      ⟨fun x y ↦ total_of (· ≤ ·) x.val y.val⟩
    let hincl : Monotone (Subtype.val : S → J) := fun _ _ e ↦ e
    let E := hincl.functor
    let : E.Final := (Monotone.final_functor_iff hincl).2 fun j ↦ by
      obtain ⟨s, hs, hjs⟩ := hS j
      exact ⟨⟨s, hs⟩, hjs⟩
    have hMono : Mono (colimit.desc (E ⋙ F) (c.whisker E)) :=
      hSmall S hSBound _ _ (fun j ↦ hc (E.obj j))
    have hComp : colimit.pre F E ≫ colimit.desc F c =
        colimit.desc (E ⋙ F) (c.whisker E) := by
      apply colimit.hom_ext
      intro j
      simp
    have : Mono (colimit.pre F E ≫ colimit.desc F c) := hComp ▸ hMono
    rw [← IsIso.inv_hom_id_assoc (colimit.pre F E) (colimit.desc F c)]
    infer_instance
  · let : IsCardinalFiltered J κ' := isCardinalFiltered_preorder J κ' (fun I g hI ↦ by
      contrapose! hI
      refine (le_of_not_gt hκ).trans ((Order.cof_le ?_).trans
        (Cardinal.mk_le_of_surjective (Set.rangeFactorization_surjective (f := g))))
      intro j
      obtain ⟨i, hi⟩ := hI j
      exact ⟨g i, Set.mem_range_self _, (total_of (· ≤ ·) j (g i)).resolve_right hi⟩)
    let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J κ'
    let : IsConnected J := IsFiltered.isConnected J
    exact (monomorphisms_stableUnder_cardinalFilteredColimits κ' J).condition
      _ _ _ _ (colimit.isColimit F) (isColimitConstCocone J c.pt) c.ι hc
      (colimit.desc F c) (fun _ ↦ by simp)

variable (C : Type u) [Category.{w} C] (ρ : Cardinal.{w}) [Fact ρ.IsRegular]
  [IsCardinalLocallyPresentable C ρ]

set_option hygiene false in
set_option quotPrecheck false in
local notation "D" => (isContinuous.{w, max (w + 1) v} C ρ).FullSubcategory
set_option hygiene false in
set_option quotPrecheck false in
local notation "J" => toContinuousPresheaves.{w, max (w + 1) v} C ρ

/-- At the finite source rank the canonical continuous-presheaf enlargement is locally
finitely presentable, so filtered colimits preserve its monomorphisms. -/
theorem monomorphisms_stableUnderFilteredColimits_continuousPresheaves_of_aleph0
    (hρ : ρ = Cardinal.aleph0) :
    (monomorphisms D).IsStableUnderFilteredColimits.{max (w + 1) v, max (w + 1) v} := by
  let : Fact (Cardinal.lift.{max (w + 1) v} ρ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let : Fact (Cardinal.aleph0.{max (w + 1) v}).IsRegular := Cardinal.fact_isRegular_aleph0
  have hPresentable : IsCardinalLocallyPresentable D (Cardinal.lift.{max (w + 1) v} ρ) :=
    isCardinalLocallyPresentable_continuousPresheaves.{w, v} C ρ
  let : IsCardinalLocallyPresentable D (Cardinal.aleph0.{max (w + 1) v}) := by
    have hLift : Cardinal.lift.{max (w + 1) v} ρ = Cardinal.aleph0 := by
      rw [hρ, Cardinal.lift_aleph0]
    have hCast {a b : Cardinal.{max (w + 1) v}} [Fact a.IsRegular] [Fact b.IsRegular]
        (e : a = b) : IsCardinalLocallyPresentable D a → IsCardinalLocallyPresentable D b := by
      subst b
      exact id
    exact hCast hLift hPresentable
  constructor
  intro K _ _
  let : IsCardinalFiltered K Cardinal.aleph0.{max (w + 1) v} :=
    (isCardinalFiltered_aleph0_iff K).2 inferInstance
  exact monomorphisms_stableUnder_cardinalFilteredColimits Cardinal.aleph0 K

variable [HasPullbacks D]

/-- A regular quotient of an original image is original. The actual kernel
pair is a subobject of the old square, and its coequalizer descends. -/
theorem mem_essImage_of_regularEpi_from_image [HasBinaryProducts C]
    [PreservesLimitsOfShape (Discrete WalkingPair) J] {X : C} {Y : D}
    (q : (J).obj X ⟶ Y) [IsRegularEpi q] : (J).essImage Y := by
  let k : pullback q q ⟶ (J).obj X ⨯ (J).obj X := prod.lift (pullback.fst q q) (pullback.snd q q)
  have : Mono k := ⟨fun g h hgh ↦ pullback.hom_ext
    (by simpa [k, Category.assoc] using hgh =≫ prod.fst)
    (by simpa [k, Category.assoc] using hgh =≫ prod.snd)⟩
  obtain ⟨K, ⟨e⟩⟩ := mem_essImage_of_mono C ρ k ⟨X ⨯ X, ⟨PreservesLimitPair.iso J X X⟩⟩
  let ff := fullyFaithful_toContinuousPresheaves.{w, max (w + 1) v} C ρ
  let a := ff.preimage (e.hom ≫ pullback.fst q q)
  let b := ff.preimage (e.hom ≫ pullback.snd q q)
  have ha : (J).map a = e.hom ≫ pullback.fst q q := ff.map_preimage _
  have hb : (J).map b = e.hom ≫ pullback.snd q q := ff.map_preimage _
  have hPair : IsKernelPair q ((J).map a) ((J).map b) :=
    IsPullback.of_iso_pullback ⟨by simp only [ha, hb, Category.assoc, pullback.condition]⟩ e
      ha.symm hb.symm
  let : PreservesColimitsOfSize.{w, w} J := preservesColimitsOfSize_toContinuousPresheaves.{w, v} C ρ
  let : PreservesColimitsOfShape WalkingParallelPair J :=
    preservesColimitsOfShape_of_equiv (AsSmall.equiv.{0, 0, w} (C := WalkingParallelPair)).symm J
  exact ⟨coequalizer a b, ⟨(isColimitOfHasCoequalizerOfPreservesColimit J a b).coconePointUniqueUpToIso
    hPair.toCoequalizer'⟩⟩

variable [HasPushouts D] [HasBinaryProducts C]
  [HasColimitsOfSize.{max (w + 1) v, max (w + 1) v} D]
  [(monomorphisms D).IsStableUnderFilteredColimits.{max (w + 1) v, max (w + 1) v}]
  [PreservesLimitsOfShape (Discrete WalkingPair) J]

omit [HasBinaryProducts C] [PreservesLimitsOfShape (Discrete WalkingPair) J]
  [(monomorphisms D).IsStableUnderFilteredColimits.{max (w + 1) v, max (w + 1) v}] in
private theorem imageModelStructure_monomorphisms_le_cofibrations_of_old_image_coverage
    [ModelCategory C] (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : ρ ≤ κ)
    (G : Bool → MorphismProperty C) (hG : ∀ b, Small.{w} (G b).toSet)
    (hleft : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.left κ)
    (hright : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.right κ)
    (hI : (G true).rlp = trivialFibrations C) (hJ : (G false).rlp = fibrations C)
    (hSource : monomorphisms C ≤ cofibrations C)
    (hImage : ∀ (X : C) {Y : D} (f : (J).obj X ⟶ Y),
      ∃ (Z : D) (e : (J).obj X ⟶ Z) (m : Z ⟶ Y),
      (J).essImage Z ∧ Mono m ∧ e ≫ m = f)
    (hChain : ∀ (K : Type (max (w + 1) v)) [PartialOrder K]
      [Std.Total (α := K) (· ≤ ·)] [Nonempty K] (F : K ⥤ D) (c : Cocone F),
      (∀ k, Mono (c.ι.app k)) → Mono (colimit.desc F c))
    (hUnion : ∀ {U V W : D} (f : U ⟶ W) (g : V ⟶ W) [Mono f] [Mono g],
      Mono (pushout.desc f g pullback.condition)) :
    letI : IsLocallyPresentable.{w} C := ⟨⟨ρ, inferInstance, inferInstance⟩⟩
    letI := (sharedSmallCore.{w, v} C ρ).imageModelStructure κ hκ G hG hleft hright hI hJ
    monomorphisms D ≤ cofibrations D := by
  let : IsLocallyPresentable.{w} C := ⟨⟨ρ, inferInstance, inferInstance⟩⟩
  let h := sharedSmallCore.{w, v} C ρ
  let := h.imageModelStructure κ hκ G hG hleft hright hI hJ
  let core := inclusion C ρ ⋙ J
  have hgen : (ObjectProperty.ofObj core.obj).IsStrongGenerator :=
    isStrongGenerator_coreImage.{w, max (w + 1) v} C ρ
  have hDetecting : (ObjectProperty.ofObj core.obj).IsDetecting := by
    intro X Y f hf
    have : Mono f := (hgen.isSeparating.mono_iff f).2 fun A hA a b e ↦ by
      obtain ⟨_, _, hUnique⟩ := hf A hA (a ≫ f)
      exact (hUnique a rfl).trans (hUnique b e.symm).symm
    exact hgen.isIso_of_mono f fun A hA g ↦ (hf A hA g).exists
  have : WellPowered.{max (w + 1) v} D := wellPowered_of_isDetecting hDetecting
  intro A B i hi
  let : Mono i := hi
  rw [← trivialFibrations_llp]
  intro E T p hp
  refine hasLiftingProperty_mono_of_effectiveUnions_of_chainColimits (J).essImage p hChain hUnion ?_ ?_ i
  · intro W S hS
    obtain ⟨X, hX, f, hf⟩ := hgen.exists_of_mono_not_isIso S.arrow
      (fun hIso ↦ hS ((Subobject.isIso_arrow_iff_eq_top S).1 hIso))
    obtain ⟨a, rfl⟩ := (ObjectProperty.ofObj_iff _ _).1 hX
    obtain ⟨Z, e, m, he, hm, fac⟩ := hImage ((inclusion C ρ).obj a) f
    let : Mono m := hm
    refine ⟨Z, m, hm, he, fun hle ↦ ?_⟩
    exact hf (e ≫ Subobject.ofMkLE m S hle) (by rw [Category.assoc, Subobject.ofMkLE_arrow, fac])
  · intro X Y m hm hY
    obtain ⟨X₀, Y₀, m₀, hm₀, ⟨e⟩⟩ := exists_mono_arrowIso_of_mem_essImage C ρ m hY
    have hc : cofibrations D ((J).map m₀) :=
      (h.imageModelStructure_map_iff κ hκ G hG hleft hright hI hJ m₀).2.1.2 (hSource m₀ hm₀)
    exact hasLiftingProperty_of_wfs _ _ (((cofibrations D).arrow_mk_iso_iff e).1 hc) hp

omit [HasBinaryProducts C] [PreservesLimitsOfShape (Discrete WalkingPair) J] in
/-- The actual image model satisfies the monomorphism clause of (A2) when unions
are effective, filtered colimits preserve monomorphisms, and source monomorphisms
are cofibrations. The old-image factorization is supplied by the shared core. -/
theorem imageModelStructure_monomorphisms_le_cofibrations_of_effectiveUnions_of_core
    [ModelCategory C] (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : ρ ≤ κ)
    (G : Bool → MorphismProperty C) (hG : ∀ b, Small.{w} (G b).toSet)
    (hleft : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.left κ)
    (hright : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.right κ)
    (hI : (G true).rlp = trivialFibrations C) (hJ : (G false).rlp = fibrations C)
    (hSource : monomorphisms C ≤ cofibrations C)
    (hUnion : ∀ {U V W : D} (f : U ⟶ W) (g : V ⟶ W) [Mono f] [Mono g],
      Mono (pushout.desc f g pullback.condition)) :
    letI : IsLocallyPresentable.{w} C := ⟨⟨ρ, inferInstance, inferInstance⟩⟩
    letI := (sharedSmallCore.{w, v} C ρ).imageModelStructure κ hκ G hG hleft hright hI hJ
    monomorphisms D ≤ cofibrations D := by
  let : IsLocallyPresentable.{w} C := ⟨⟨ρ, inferInstance, inferInstance⟩⟩
  refine imageModelStructure_monomorphisms_le_cofibrations_of_old_image_coverage C ρ κ hκ
    G hG hleft hright hI hJ hSource ?_ mono_colimit_desc_of_filtered_chain hUnion
  intro X Y f
  obtain ⟨Z, e, m, hZ, _, hm, fac⟩ :=
    (sharedSmallCore.{w, v} C ρ).exists_strongEpi_mono_factorization_of_mem_essImage f
      ⟨X, ⟨Iso.refl _⟩⟩
  exact ⟨Z, e, m, hZ, hm, fac⟩

omit [(monomorphisms D).IsStableUnderFilteredColimits.{max (w + 1) v, max (w + 1) v}]
  [HasBinaryProducts C] [PreservesLimitsOfShape (Discrete WalkingPair) J] in
/-- At an arbitrary source rank, it suffices to assume that chains below that rank
have monomorphic colimit comparisons to their fixed ambient object. Chains of larger
cofinality are handled by the lifted presentability rank. -/
theorem imageModelStructure_monomorphisms_le_cofibrations_of_effectiveUnions_of_smallChains
    [ModelCategory C] (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : ρ ≤ κ)
    (G : Bool → MorphismProperty C) (hG : ∀ b, Small.{w} (G b).toSet)
    (hleft : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.left κ)
    (hright : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.right κ)
    (hI : (G true).rlp = trivialFibrations C) (hJ : (G false).rlp = fibrations C)
    (hSource : monomorphisms C ≤ cofibrations C)
    (hSmall : ∀ (K : Type (max (w + 1) v)) [PartialOrder K] [Std.Total (α := K) (· ≤ ·)]
      [Nonempty K] (_ : HasCardinalLT K (Cardinal.lift.{max (w + 1) v} ρ)) (F : K ⥤ D) (c : Cocone F),
      (∀ k, Mono (c.ι.app k)) → Mono (colimit.desc F c))
    (hUnion : ∀ {U V W : D} (f : U ⟶ W) (g : V ⟶ W) [Mono f] [Mono g],
      Mono (pushout.desc f g pullback.condition)) :
    letI : IsLocallyPresentable.{w} C := ⟨⟨ρ, inferInstance, inferInstance⟩⟩
    letI := (sharedSmallCore.{w, v} C ρ).imageModelStructure κ hκ G hG hleft hright hI hJ
    monomorphisms D ≤ cofibrations D := by
  let : IsLocallyPresentable.{w} C := ⟨⟨ρ, inferInstance, inferInstance⟩⟩
  let hD := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C ρ
  have hChain := mono_colimit_desc_of_small_chain_colimits.{w, max (w + 1) v} ρ hD hSmall
  refine imageModelStructure_monomorphisms_le_cofibrations_of_old_image_coverage C ρ κ hκ
    G hG hleft hright hI hJ hSource ?_ hChain hUnion
  intro X Y f
  obtain ⟨Z, e, m, hZ, _, hm, fac⟩ :=
    (sharedSmallCore.{w, v} C ρ).exists_strongEpi_mono_factorization_of_mem_essImage f
      ⟨X, ⟨Iso.refl _⟩⟩
  exact ⟨Z, e, m, hZ, hm, fac⟩

omit [(monomorphisms D).IsStableUnderFilteredColimits.{max (w + 1) v, max (w + 1) v}]
  [HasBinaryProducts C] [PreservesLimitsOfShape (Discrete WalkingPair) J] in
/-- The effective-union transfer of the monomorphism clause of (A2) for the
finitely presentable core. The model generator rank `κ` may be larger. -/
theorem imageModelStructure_monomorphisms_le_cofibrations_of_effectiveUnions_of_aleph0
    [ModelCategory C] (hρ : ρ = Cardinal.aleph0) (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : ρ ≤ κ)
    (G : Bool → MorphismProperty C) (hG : ∀ b, Small.{w} (G b).toSet)
    (hleft : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.left κ)
    (hright : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.right κ)
    (hI : (G true).rlp = trivialFibrations C) (hJ : (G false).rlp = fibrations C)
    (hSource : monomorphisms C ≤ cofibrations C)
    (hUnion : ∀ {U V W : D} (f : U ⟶ W) (g : V ⟶ W) [Mono f] [Mono g],
      Mono (pushout.desc f g pullback.condition)) :
    letI : IsLocallyPresentable.{w} C := ⟨⟨ρ, inferInstance, inferInstance⟩⟩
    letI := (sharedSmallCore.{w, v} C ρ).imageModelStructure κ hκ G hG hleft hright hI hJ
    monomorphisms D ≤ cofibrations D := by
  let := monomorphisms_stableUnderFilteredColimits_continuousPresheaves_of_aleph0.{w, v} C ρ hρ
  exact imageModelStructure_monomorphisms_le_cofibrations_of_effectiveUnions_of_core C ρ κ hκ
    G hG hleft hright hI hJ hSource hUnion

/-- The actual image model satisfies the monomorphism clause of (A2) when maps
out of old objects have regular image factorizations, unions are effective, and
filtered colimits of monomorphisms are monomorphisms. -/
theorem imageModelStructure_monomorphisms_le_cofibrations_of_effectiveUnions
    [ModelCategory C] (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : ρ ≤ κ)
    (G : Bool → MorphismProperty C) (hG : ∀ b, Small.{w} (G b).toSet)
    (hleft : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.left κ)
    (hright : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.right κ)
    (hI : (G true).rlp = trivialFibrations C) (hJ : (G false).rlp = fibrations C)
    (hSource : monomorphisms C ≤ cofibrations C)
    (hImage : ∀ (X : C) {Y : D} (f : (J).obj X ⟶ Y),
      ∃ (Z : D) (e : (J).obj X ⟶ Z) (m : Z ⟶ Y),
      IsRegularEpi e ∧ Mono m ∧ e ≫ m = f)
    (hUnion : ∀ {U V W : D} (f : U ⟶ W) (g : V ⟶ W) [Mono f] [Mono g],
      Mono (pushout.desc f g pullback.condition)) :
    letI : IsLocallyPresentable.{w} C := ⟨⟨ρ, inferInstance, inferInstance⟩⟩
    letI := (sharedSmallCore.{w, v} C ρ).imageModelStructure κ hκ G hG hleft hright hI hJ
    monomorphisms D ≤ cofibrations D := by
  refine imageModelStructure_monomorphisms_le_cofibrations_of_old_image_coverage C ρ κ hκ
    G hG hleft hright hI hJ hSource ?_ mono_colimit_desc_of_filtered_chain hUnion
  intro X Y f
  obtain ⟨Z, e, m, he, hm, fac⟩ := hImage X f
  let : IsRegularEpi e := he
  exact ⟨Z, e, m, mem_essImage_of_regularEpi_from_image C ρ e, hm, fac⟩

end

end HigherToposTheory.PresentableUniverseCore
