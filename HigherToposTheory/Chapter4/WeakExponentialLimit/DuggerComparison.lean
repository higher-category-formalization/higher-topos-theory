module

public import HigherToposTheory.Chapter1.SmallObjectPreservation
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter1.ProperModelCategories
public import HigherToposTheory.Chapter1.AccessibleSubcategories
import HigherToposTheory.Chapter1.WeakSaturationMinimality
import all HigherToposTheory.Chapter1.AccessibleSmithRecognition
import all HigherToposTheory.Chapter1.HomotopyPushout
import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence

/-!
# The localization step in a Dugger presentation for HTT A.3.6.15

Start with a left proper source `N` and an ordinary Quillen adjunction
`L : N ⥤ M`, `G : M ⥤ N`. The target `M` of `L` is the original model
on printed p. 903; neither properness nor enrichment is required of it.
The candidate localized class is detected by `L` **after** cofibrant
replacement in `N`. One must check the Quillen condition even for maps
whose sources are not cofibrant.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

universe u v w v' w'

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

section Replacement

variable {M : Type v} [Category.{w} M] [ModelCategory M]

private def fromInitial : M ⥤ Arrow M where
  obj X := Arrow.mk (initial.to X)
  map f := Arrow.homMk (𝟙 _) f (initial.hom_ext _ _)
  map_id _ := Arrow.hom_ext _ _ rfl rfl
  map_comp _ _ := Arrow.hom_ext _ _ (Category.id_comp _).symm rfl

variable [IsLocallyPresentable.{u} M] {I : MorphismProperty M} [IsSmall.{u} I]
  (hI : I.rlp = trivialFibrations M)

private def cofFactor : FunctorialFactorizationData (cofibrations M) (trivialFibrations M) := by
  let data := (exists_smallObjectFactorization I).choose
  have hL : weakSaturation.{u} I = cofibrations M := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, hI, trivialFibrations_llp]
  exact
    { Z := data.Z
      i := data.i
      p := data.p
      fac := data.fac
      hi a := hL.le _ (data.hi a)
      hp a := hI.le _ (data.hp a) }

/-- The middle objects in the factorizations of `∅ ⟶ X`. -/
def cofReplacement : M ⥤ M := fromInitial ⋙ (cofFactor hI).Z

/-- The natural trivial fibration from the cofibrant replacement. -/
def cofProjection : cofReplacement hI ⟶ 𝟭 M where
  app X := (cofFactor hI).p.app (fromInitial.obj X)
  naturality _ _ f := (cofFactor hI).p.naturality (fromInitial.map f)

theorem cofReplacement_cofibrant (X : M) : IsCofibrant ((cofReplacement hI).obj X) :=
  (isCofibrant_iff_of_isInitial ((cofFactor hI).i.app (fromInitial.obj X)) initialIsInitial).2
    ((cofibration_iff _).2 ((cofFactor hI).hi _))

theorem cofProjection_trivial (X : M) :
    Fibration ((cofProjection hI).app X) ∧ WeakEquivalence ((cofProjection hI).app X) :=
  (mem_trivialFibrations_iff _).1 ((cofFactor hI).hp (fromInitial.obj X))

end Replacement

variable {M : Type v} [Category.{w} M] [ModelCategory M]
  {N : Type v'} [Category.{w'} N] [ModelCategory N]
  {L : N ⥤ M} {G : M ⥤ N} {adj : L ⊣ G} (q : IsQuillenAdjunction adj)
  [IsLocallyPresentable.{u} N] {I : MorphismProperty N} [IsSmall.{u} I]
  (hI : I.rlp = trivialFibrations N)

/-- The inverse image along the left derived functor, on actual arrows. -/
@[expose] def presentationEquivalences (L : N ⥤ M) : MorphismProperty N :=
  (weakEquivalences M).inverseImage (cofReplacement hI ⋙ L)

include q in
theorem le_presentationEquivalences : weakEquivalences N ≤ presentationEquivalences hI L := by
  intro X Y f hf
  let := (cofProjection_trivial hI X).2
  let := (cofProjection_trivial hI Y).2
  let : WeakEquivalence ((𝟭 N).map f) := (weakEquivalence_iff _).2 hf
  let := weakEquivalence_of_postcomp_of_fac ((cofProjection hI).naturality f)
  let := cofReplacement_cofibrant hI X
  let := cofReplacement_cofibrant hI Y
  exact (weakEquivalence_iff _).1 (q.map_weakEquivalence_of_cofibrant ((cofReplacement hI).map f))

include q in
/-- Only on cofibrant objects can one discard the replacement. -/
theorem presentationEquivalences_iff_of_cofibrant {X Y : N} [IsCofibrant X] [IsCofibrant Y]
    (f : X ⟶ Y) : presentationEquivalences hI L f ↔ WeakEquivalence (L.map f) := by
  let := cofReplacement_cofibrant hI X
  let := cofReplacement_cofibrant hI Y
  let := (cofProjection_trivial hI X).2
  let := (cofProjection_trivial hI Y).2
  let : IsCofibrant ((𝟭 N).obj X) := inferInstanceAs (IsCofibrant X)
  let : IsCofibrant ((𝟭 N).obj Y) := inferInstanceAs (IsCofibrant Y)
  let := q.map_weakEquivalence_of_cofibrant ((cofProjection hI).app X)
  let := q.map_weakEquivalence_of_cofibrant ((cofProjection hI).app Y)
  have e := L.congr_map ((cofProjection hI).naturality f)
  rw [L.map_comp, L.map_comp, Functor.id_map] at e
  change weakEquivalences M (L.map ((cofReplacement hI).map f)) ↔ _
  rw [← weakEquivalence_iff, ← weakEquivalence_postcomp_iff _ (L.map ((cofProjection hI).app Y)),
    e, weakEquivalence_precomp_iff]

include q in
/-- For a cofibration `i`, replace its source, factor the composite, and
push the new cofibration back out to the original source. Left properness
makes the residual map an *old* weak equivalence. Factoring it once more
exhibits `i` as a retract. Thus to test lifting against the new trivial
cofibrations, it suffices to test the old ones and the new ones with
cofibrant source. -/
theorem lift_of_presentationEquivalences (hP : IsLeftProper N)
    {U V : N} (g : U ⟶ V)
    (hold : ∀ ⦃A B : N⦄ (f : A ⟶ B), trivialCofibrations N f → HasLiftingProperty f g)
    (hnew : ∀ ⦃A B : N⦄ [IsCofibrant A] (f : A ⟶ B) [Cofibration f],
      WeakEquivalence (L.map f) → HasLiftingProperty f g)
    {X Y : N} (i : X ⟶ Y) (hi : cofibrations N i) (hw : presentationEquivalences hI L i) :
    HasLiftingProperty i g := by
  let p := (cofProjection hI).app X
  let d := factorizationData (cofibrations N) (trivialFibrations N) (p ≫ i)
  let := cofReplacement_cofibrant hI X
  let := (cofibration_iff _).2 d.hi
  let := isCofibrant_of_cofibration d.i
  let hp : WeakEquivalence p := (cofProjection_trivial hI X).2
  let hd := ((mem_trivialFibrations_iff _).1 d.hp).2
  let W := presentationEquivalences hI L
  let : W.HasTwoOutOfThreeProperty := by unfold W presentationEquivalences; infer_instance
  have h := le_presentationEquivalences q hI
  have hw' : W d.i := W.of_postcomp _ _ (h _ (mem_weakEquivalences d.p))
    (by rw [d.fac]; exact W.comp_mem _ _ (h _ (mem_weakEquivalences p)) hw)
  have hL : (single g).llp d.i := by
    rintro _ _ _ ⟨⟩
    exact hnew d.i ((presentationEquivalences_iff_of_cofibrant q hI d.i).1 hw')
  let t := pushout.desc d.p i d.fac
  have ht : pushout.inl d.i p ≫ t = d.p := pushout.inl_desc ..
  let := (isLeftProper_iff N).1 hP (IsPushout.of_hasPushout d.i p) inferInstance hp
  let := weakEquivalence_of_precomp_of_fac ht
  let e := factorizationData (trivialCofibrations N) (fibrations N) t
  let := ((mem_trivialCofibrations_iff _).1 e.hi).2
  let := weakEquivalence_of_precomp_of_fac e.fac
  let : HasLiftingProperty i e.p := hasLiftingProperty_of_wfs _ _ hi
    ((mem_trivialFibrations_iff _).2 ⟨(fibration_iff _).2 e.hp, inferInstance⟩)
  have fac : (pushout.inr d.i p ≫ e.i) ≫ e.p = i := by
    rw [Category.assoc, e.fac]; exact pushout.inr_desc ..
  suffices h : (single g).llp i from h g ⟨()⟩
  apply (single g).llp.of_retract (RetractArrow.ofLeftLiftingProperty fac)
  refine (single g).llp.comp_mem _ _
    ((single g).llp.of_isPushout (IsPushout.of_hasPushout d.i p).flip hL) ?_
  rintro _ _ _ ⟨⟩
  exact hold _ e.hi

include q in
/-- Apply the lifting criterion to the right adjoint of each fibration. -/
theorem map_trivialCofibration_of_presentationEquivalences (hP : IsLeftProper N)
    {X Y : N} (i : X ⟶ Y) (hi : cofibrations N i) (hw : presentationEquivalences hI L i) :
    trivialCofibrations M (L.map i) := by
  rw [← fibrations_llp]
  intro U V g hg
  apply (adj.hasLiftingProperty_iff _ _).2
  refine lift_of_presentationEquivalences q hI hP (G.map g) ?_ ?_ i hi hw
  · intro A B f hf
    exact (adj.hasLiftingProperty_iff _ _).1
      (hasLiftingProperty_of_wfs _ _ (q.map_trivialCofibration f hf) hg)
  intro A B _ f _ hwf
  exact (adj.hasLiftingProperty_iff _ _).1 (hasLiftingProperty_of_wfs _ _
    (show trivialCofibrations M (L.map f) from
      ⟨q.map_cofibration _ (mem_cofibrations f), (weakEquivalence_iff _).1 hwf⟩) hg)

/-- Homotopical surjectivity is tested on a *single* cofibrant replacement
of `G Y` for each fibrant `Y`, before changing the source model. -/
@[expose] def HomotopicallySurjective (adj : L ⊣ G) : Prop :=
  ∀ (Y : M) [IsFibrant Y], WeakEquivalence ((adj.homEquiv _ Y).symm
    ((cofProjection hI).app (G.obj Y)))

include q in
/-- Lift the given map through the chosen replacement. The transpose is
then the composite of the image of that lift and the derived counit. -/
theorem presentationEquivalences_iff_transpose (hs : HomotopicallySurjective hI adj)
    {X : N} {Y : M} [IsCofibrant X] [IsFibrant Y] (f : X ⟶ G.obj Y) :
    presentationEquivalences hI L f ↔ WeakEquivalence ((adj.homEquiv X Y).symm f) := by
  let p := (cofProjection hI).app (G.obj Y)
  obtain ⟨_, _⟩ := cofProjection_trivial hI (G.obj Y)
  let := cofReplacement_cofibrant hI (G.obj Y)
  let sq : CommSq (initial.to _) (initial.to X) p f := ⟨initial.hom_ext _ _⟩
  let W := presentationEquivalences hI L
  let : W.HasTwoOutOfThreeProperty := by unfold W presentationEquivalences; infer_instance
  have hp : W p := le_presentationEquivalences q hI _ (mem_weakEquivalences p)
  let := hs Y
  rw [← sq.fac_right, adj.homEquiv_naturality_left_symm, weakEquivalence_postcomp_iff]
  exact (show W (sq.lift ≫ p) ↔ W sq.lift from
    ⟨fun h ↦ W.of_postcomp _ _ hp h, fun h ↦ W.comp_mem _ _ h hp⟩).trans
      (presentationEquivalences_iff_of_cofibrant q hI _)

include q in
/-- Change the source model, keeping the very same ordinary adjunction.
No Quillen-equivalence hypothesis on either model structure is used. -/
theorem quillenEquivalence_of_presentationEquivalences (hP : IsLeftProper N)
    (hs : HomotopicallySurjective hI adj) :
    let C := cofibrations N
    let W := presentationEquivalences hI L
    ∀ m : ModelCategory N, letI := m
      cofibrations N = C → weakEquivalences N = W →
      ∃ q' : IsQuillenAdjunction adj, q'.WeakEquivalenceCriterion := by
  let C := cofibrations N
  let W := presentationEquivalences hI L
  have ht {X Y : N} (i : X ⟶ Y) := map_trivialCofibration_of_presentationEquivalences q hI hP i
  have hc : ∀ (X : N) (Y : M) [IsFibrant Y], C (initial.to X) → ∀ f : X ⟶ G.obj Y,
      W f ↔ WeakEquivalence ((adj.homEquiv X Y).symm f) := by
    intro X Y _ hX f
    let : IsCofibrant X := (isCofibrant_iff X).2 ((cofibration_iff _).2 hX)
    exact presentationEquivalences_iff_transpose q hI hs f
  have hL : C ≤ (cofibrations M).inverseImage L := fun _ _ i hi ↦ q.map_cofibration i hi
  intro _ _ m hC hW
  refine ⟨⟨fun _ _ i hi ↦ hL i (hC.le _ hi), fun _ _ i hi ↦
    ht i (hC.le _ hi.1) (hW.le _ hi.2)⟩, ?_⟩
  intro X Y _ _ f
  rw [weakEquivalence_iff, hW]
  exact hc X Y (hC.le _ (mem_cofibrations _)) f

include q in
/-- Resolve the whole span before applying `L`. Its resolved left leg
becomes a trivial cofibration, so this requires no properness of `M`. -/
theorem presentationEquivalences_cobaseChange (hP : IsLeftProper N) :
    (presentationEquivalences hI L).IsStableUnderCobaseChangeAgainst (cofibrations N) := by
  constructor
  intro A B i hi
  constructor
  intro A' B' i' j' j sq hj
  let W := presentationEquivalences hI L
  let : W.HasTwoOutOfThreeProperty := by unfold W presentationEquivalences; infer_instance
  let R := CofibrantSpanResolution.ofSpan j i
  let := (cofibration_iff _).2 hi
  let := R.cofibrant_apex
  let := R.cofibration_i
  let := R.cofibration_j
  let := isCofibrant_of_cofibration R.i
  let := isCofibrant_of_cofibration R.j
  let := isCofibrant_of_cofibration (pushout.inr R.i R.j)
  have h := le_presentationEquivalences q hI
  have hRi : W R.i := W.of_postcomp _ _ (h _ ((weakEquivalence_iff _).1 R.weakEquivalence_π₀))
    (by rw [R.i_π₀]; exact W.comp_mem _ _ (h _ ((weakEquivalence_iff _).1 R.weakEquivalence_π)) hj)
  have hL : trivialCofibrations M (L.map R.i) :=
    ⟨q.map_cofibration _ (mem_cofibrations _), (weakEquivalence_iff _).1
      ((presentationEquivalences_iff_of_cofibrant q hI R.i).1 hRi)⟩
  let := adj.isLeftAdjoint
  have hR : W (pushout.inr R.i R.j) :=
    (presentationEquivalences_iff_of_cofibrant q hI _).2
      ((mem_trivialCofibrations_iff _).1 ((trivialCofibrations M).of_isPushout
        ((IsPushout.of_hasPushout R.i R.j).map L).flip hL)).2
  have ht := isHomotopyPushout_of_isPushout sq.flip (.inr hP) R
  apply W.of_precomp R.π₁ _ (h _ ((weakEquivalence_iff _).1 R.weakEquivalence_π₁))
  rw [← R.inr_comparison sq.flip.toCommSq]
  exact W.comp_mem _ _ hR (h _ ((weakEquivalence_iff _).1 ht))

include q in
/-- Smith recognition constructs the source of the Quillen equivalence
and its small generating families. Accessibility and saturation
below concern only the explicitly specified inverse-image class. -/
theorem exists_localizedQuillenEquivalence (hP : IsLeftProper N)
    (hs : HomotopicallySurjective hI adj)
    (ha : IsAccessibleSubcategory.{u} (fun a : Arrow N ↦ presentationEquivalences hI L a.hom))
    (hw : IsWeaklySaturated.{u} (cofibrations N ⊓ presentationEquivalences hI L)) :
    let C := cofibrations N
    let W := presentationEquivalences hI L
    ∃ m : ModelCategory N, letI := m
      IsLeftProper N ∧ cofibrations N = C ∧ weakEquivalences N = W ∧
      I.rlp = trivialFibrations N ∧ (∃ T : MorphismProperty N, IsSmall.{u} T ∧ T.rlp = fibrations N) ∧
      ∃ q' : IsQuillenAdjunction adj, q'.WeakEquivalenceCriterion := by
  let W := presentationEquivalences hI L
  let : W.HasTwoOutOfThreeProperty := by unfold W presentationEquivalences; infer_instance
  have e : weakSaturation.{u} I = cofibrations N := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, hI, trivialFibrations_llp]
  have hIR : I.rlp ≤ W := by
    rw [hI]
    exact le_trans inf_le_right (le_presentationEquivalences q hI)
  have hc := presentationEquivalences_cobaseChange q hI hP
  rw [← e] at hw hc
  have he := quillenEquivalence_of_presentationEquivalences q hI hP hs
  obtain ⟨m, hp, hC, hW, _, T, s, hT⟩ :=
    exists_leftProper_combinatorialModelCategory_of_accessible W I ha hc hIR
  refine ⟨m, hp, hC.trans e, hW, ?_, ⟨T, s, ?_⟩,
    he m (hC.trans e) hW⟩
  · rw [← cofibrations_rlp, hC, rlp_weakSaturation]
  · rw [← trivialCofibrations_rlp, hT, rlp_weakSaturation]

end

end HigherToposTheory.WeakExponentialLimit
