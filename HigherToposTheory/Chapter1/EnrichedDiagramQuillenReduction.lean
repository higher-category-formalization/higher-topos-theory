module

public import HigherToposTheory.Chapter1.EnrichedDiagramHomotopyEvaluation
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomLimits
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedCancellation
public import HigherToposTheory.Chapter3.EnrichedModel.FullModel
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomCofibrations
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts

/-!
# The product factorization in HTT A.3.3.8
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  HomotopicalAlgebra MorphismProperty

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace HigherToposTheory.EnrichedFunctorCategory

universe w u a h

open EnrichedModel

attribute [local instance] EnrichedModel.enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [(weakEquivalences V).IsMonoidal]

local notation "CatV" => EnrichedModel.Enr (V := V)

section Product

omit [(weakEquivalences V).IsMonoidal]

private def pairDiagram (X Y : CatV) : Discrete (ULift.{w} WalkingPair) ⥤ CatV :=
  Discrete.functor (fun t ↦ WalkingPair.casesOn t.down X Y)

private abbrev indexProduct (X Y : CatV) : CatV := limitEnriched (pairDiagram X Y)

private abbrev indexFst (X Y : CatV) : indexProduct X Y ⟶ X :=
  limitEnrichedProjection (pairDiagram X Y) ⟨⟨.left⟩⟩

private abbrev indexSnd (X Y : CatV) : indexProduct X Y ⟶ Y :=
  limitEnrichedProjection (pairDiagram X Y) ⟨⟨.right⟩⟩

private def indexPairCone {X Y Z : CatV} (f : Z ⟶ X) (g : Z ⟶ Y) :
    Cone (pairDiagram X Y) where
  pt := Z
  π := Discrete.natTrans (fun ⟨⟨j⟩⟩ ↦ match j with
    | .left => f
    | .right => g)

private def indexPair {X Y Z : CatV} (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ indexProduct X Y :=
  limitEnrichedLift _ (indexPairCone f g)

private theorem indexPair_fst {X Y Z : CatV} (f : Z ⟶ X) (g : Z ⟶ Y) :
    indexPair f g ≫ indexFst X Y = f :=
  (limitEnrichedIsLimit (pairDiagram X Y)).fac (indexPairCone f g) ⟨⟨.left⟩⟩

private theorem indexPair_snd {X Y Z : CatV} (f : Z ⟶ X) (g : Z ⟶ Y) :
    indexPair f g ≫ indexSnd X Y = g :=
  (limitEnrichedIsLimit (pairDiagram X Y)).fac (indexPairCone f g) ⟨⟨.right⟩⟩

private def indexProductHomLimit (X Y : CatV) (x y : indexProduct X Y) :
    IsLimit (BinaryFan.mk ((indexFst X Y).map x y) ((indexSnd X Y).map x y)) := by
  let h := originalHomConeIsLimit (limitEnrichedIsLimit (pairDiagram X Y)) x y
  let fan (s : BinaryFan ((indexFst X Y).obj x ⟶[V] (indexFst X Y).obj y)
      ((indexSnd X Y).obj x ⟶[V] (indexSnd X Y).obj y)) :
      Cone (limitHomDiagram (pairDiagram X Y) (coneObject (limitEnrichedCone _) x)
        (coneObject (limitEnrichedCone _) y)) :=
    { pt := s.pt
      π := Discrete.natTrans (fun ⟨⟨j⟩⟩ ↦
        match j with
        | .left => s.fst
        | .right => s.snd) }
  refine BinaryFan.IsLimit.mk _ (fun {_} a b ↦ h.lift (fan (BinaryFan.mk a b))) ?_ ?_ ?_
  · intro Z a b
    exact h.fac (fan (BinaryFan.mk a b)) ⟨⟨.left⟩⟩
  · intro Z a b
    exact h.fac (fan (BinaryFan.mk a b)) ⟨⟨.right⟩⟩
  · intro Z a b k h₁ h₂
    apply h.hom_ext
    rintro ⟨⟨j⟩⟩
    cases j
    · exact h₁.trans (h.fac (fan (BinaryFan.mk a b)) ⟨⟨.left⟩⟩).symm
    · exact h₂.trans (h.fac (fan (BinaryFan.mk a b)) ⟨⟨.right⟩⟩).symm

private def indexProductHomIso (X Y : CatV) (x y : indexProduct X Y) :
    (x ⟶[V] y) ≅ ((indexFst X Y).obj x ⟶[V] (indexFst X Y).obj y) ⨯
      ((indexSnd X Y).obj x ⟶[V] (indexSnd X Y).obj y) :=
  (indexProductHomLimit X Y x y).conePointUniqueUpToIso (limit.isLimit _)

private theorem indexProductHomIso_fst (X Y : CatV) (x y : indexProduct X Y) :
    (indexProductHomIso X Y x y).hom ≫ prod.fst = (indexFst X Y).map x y :=
  IsLimit.conePointUniqueUpToIso_hom_comp (indexProductHomLimit X Y x y) (limit.isLimit _) ⟨.left⟩

private theorem indexProductHomIso_snd (X Y : CatV) (x y : indexProduct X Y) :
    (indexProductHomIso X Y x y).hom ≫ prod.snd = (indexSnd X Y).map x y :=
  IsLimit.conePointUniqueUpToIso_hom_comp (indexProductHomLimit X Y x y) (limit.isLimit _) ⟨.right⟩

end Product

section Graph

variable
  (monoCof : ∀ ⦃X Y : V⦄ (f : X ⟶ Y) [Mono f], cofibrations V f)
  (prodCof : ∀ ⦃X Y X' Y' : V⦄ (f : X ⟶ Y) (g : X' ⟶ Y'),
    cofibrations V f → cofibrations V g → cofibrations V (prod.map f g))

omit [(weakEquivalences V).IsMonoidal] in
private theorem indexPair_homMap {X Y Z : CatV} (f : Z ⟶ X) (g : Z ⟶ Y) (x y : Z) :
    (indexPair f g).map x y ≫ (indexProductHomIso X Y ((indexPair f g).obj x)
      ((indexPair f g).obj y)).hom = prod.lift (f.map x y) (g.map x y) := by
  apply prod.hom_ext
  · erw [Category.assoc, indexProductHomIso_fst, prod.lift_fst]
    have h := mapHom_congr (indexPair_fst f g) (x := x) (y := y) rfl rfl rfl rfl
    erw [FilteredEnrichedColimits.mapHom_rfl, FilteredEnrichedColimits.mapHom_rfl] at h
    exact h
  · erw [Category.assoc, indexProductHomIso_snd, prod.lift_snd]
    have h := mapHom_congr (indexPair_snd f g) (x := x) (y := y) rfl rfl rfl rfl
    erw [FilteredEnrichedColimits.mapHom_rfl, FilteredEnrichedColimits.mapHom_rfl] at h
    exact h

omit [(weakEquivalences V).IsMonoidal] in
include monoCof prodCof in
private theorem indexPair_homCofibration {X Y Z : CatV} (f : Z ⟶ X) (g : Z ⟶ Y)
    (hg : ∀ x y, cofibrations V (g.map x y)) (x y : Z) :
    cofibrations V ((indexPair f g).map x y) := by
  let e := indexProductHomIso X Y ((indexPair f g).obj x) ((indexPair f g).obj y)
  apply (cancel_right_of_respectsIso (cofibrations V) _ e.hom).1
  rw [show _ ≫ e.hom = prod.lift (f.map x y) (g.map x y) from indexPair_homMap f g x y]
  let δ := prod.lift (f.map x y) (𝟙 (x ⟶[V] y))
  have : Mono δ := mono_of_mono_fac (prod.lift_snd (f.map x y) (𝟙 (x ⟶[V] y)))
  have h : δ ≫ prod.map (𝟙 _) (g.map x y) = prod.lift (f.map x y) (g.map x y) := by
    apply prod.hom_ext
    · simp [δ]
    · simp [δ]
  rw [← h]
  exact (cofibrations V).comp_mem _ _ (monoCof δ) (prodCof _ _ (of_isIso _ _) (hg x y))

omit [(weakEquivalences V).IsMonoidal] in
include monoCof in
private theorem indexSection_homCofibration {X Y : CatV} (g : X ⟶ Y) (x y : X) :
    cofibrations V ((indexPair (𝟙 X) g).map x y) := by
  have h := mapHom_congr (indexPair_fst (𝟙 X) g) (x := x) (y := y) rfl rfl rfl rfl
  erw [FilteredEnrichedColimits.mapHom_rfl, FilteredEnrichedColimits.mapHom_rfl] at h
  change _ ≫ _ = 𝟙 (x ⟶[V] y) at h
  have : Mono ((indexPair (𝟙 X) g).map x y) := mono_of_mono_fac h
  exact monoCof _

private theorem indexFst_weakEquivalence (X Y : CatV) (g : X ⟶ Y)
    (hY : ∀ x y : Y, trivialFibrations V (terminal.from (x ⟶[V] y))) :
    enrichedWeakEquivalences V (indexFst X Y) := by
  refine enrichedWeakEquivalences_of_surjective V _ ?_ ?_
  · intro x
    exact ⟨(indexPair (𝟙 X) g).obj x,
      congrArg (fun k : X ⟶ X ↦ k.obj x) (indexPair_fst (𝟙 X) g)⟩
  · intro x y
    have h := IsPullback.of_is_product' (indexProductHomLimit X Y x y) terminalIsTerminal
    have hs : trivialFibrations V ((indexFst X Y).map x y) :=
      (trivialFibrations V).of_isPullback h.flip (hY _ _)
    exact (weakEquivalence_iff _).2 hs.2

end Graph

section Factorization

variable [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]

private local instance (K : V) : PreservesColimit (Functor.empty.{0} V) (tensorLeft K) := by
  let : PreservesColimitsOfSize.{0,0} (tensorLeft K) :=
    preservesColimitsOfSize_of_univLE.{w,w,0,0} _
  infer_instance

private local instance (K : V) : PreservesColimit (Functor.empty.{0} V) (tensorRight K) := by
  let : PreservesColimitsOfSize.{0,0} (tensorRight K) :=
    preservesColimitsOfSize_of_univLE.{w,w,0,0} _
  infer_instance

private def terminalIndex : CatV :=
  @EnrichedCat.of V _ _ PUnit.{w+1}
    { Hom := fun _ _ ↦ ⊤_ V
      id := fun _ ↦ terminal.from _
      comp := fun _ _ _ ↦ terminal.from _
      id_comp := fun _ _ ↦ terminalIsTerminal.hom_ext _ _
      comp_id := fun _ _ ↦ terminalIsTerminal.hom_ext _ _
      assoc := fun _ _ _ _ ↦ terminalIsTerminal.hom_ext _ _ }

private def terminalIndexFrom (X : CatV) : X ⟶ terminalIndex (V := V) where
  obj _ := PUnit.unit
  map _ _ := terminal.from _
  map_id _ := terminalIsTerminal.hom_ext _ _
  map_comp _ _ _ := terminalIsTerminal.hom_ext _ _

private def terminalIndexIsTerminal : IsTerminal (terminalIndex (V := V)) :=
  IsTerminal.ofUniqueHom terminalIndexFrom (fun X f ↦ by
    refine EnrichedFunctor.ext V (F := f) (G := terminalIndexFrom X) (fun x ↦ ?_) ?_
    · change (show PUnit.{w+1} from f.obj x) = PUnit.unit
      exact Subsingleton.elim _ _
    · exact fun _ _ ↦ terminalIsTerminal.hom_ext _ _)

variable [IsLocallyPresentable.{w} V]
  [M : ModelCategory (EnrichedModel.Enr (V := V))]
  {K : Type w} {U W : K → V} (i : ∀ k, U k ⟶ W k)
  (hgen : weakSaturation.{w} (ofHoms i) = cofibrations V)
  (hcat : @cofibrations (EnrichedModel.Enr (V := V)) _ M.categoryWithCofibrations =
    weakSaturation.{w} (sourceCofibrationGenerators i))

omit [(weakEquivalences V).IsMonoidal] in
include hgen hcat in
private theorem hom_trivialFibration_of_catTrivialFibration {X Y : CatV} (p : X ⟶ Y)
    (hp : trivialFibrations CatV p) (x y : X) :
    trivialFibrations V (p.map x y) := by
  rw [← cofibrations_rlp] at hp ⊢
  rw [hcat, rlp_weakSaturation] at hp
  rw [← hgen, rlp_weakSaturation]
  rintro _ _ _ ⟨k⟩
  exact lifts_on_hom_of_lifts_walkingArrow p (i k) (hp _ (ofHoms.mk (some k))) x y

private def twoIndices (C D : CatV) (t : ULift.{w} WalkingPair) : CatV :=
  WalkingPair.casesOn t.down C D

omit [(weakEquivalences V).IsMonoidal] in
include hgen hcat in
/-- Factor the actual map from the enriched coproduct to the terminal enriched
category. Its trivial-fibration factor has a trivial fibration on every original hom. -/
theorem exists_contractibleIndexSpan (C D : CatV)
    (localCof : ∀ ⦃X Y : CatV⦄ (f : X ⟶ Y), cofibrations CatV f →
      ∀ x y, cofibrations V (f.map x y)) :
    ∃ (E : CatV) (jC : C ⟶ E) (jD : D ⟶ E),
      IsFibrant E ∧ (∀ x y, cofibrations V (jC.map x y)) ∧
      (∀ x y, cofibrations V (jD.map x y)) ∧
        (∀ x y : E, trivialFibrations V (terminal.from (x ⟶[V] y))) := by
  let Z := EnrichedCoproducts.obj (twoIndices C D)
  let d := factorizationData (cofibrations CatV) (trivialFibrations CatV) (terminalIndexFrom Z)
  let jC : C ⟶ Z := EnrichedCoproducts.ι (twoIndices C D) ⟨.left⟩
  let jD : D ⟶ Z := EnrichedCoproducts.ι (twoIndices C D) ⟨.right⟩
  refine ⟨d.Z, jC ≫ d.i, jD ≫ d.i, ?_, ?_, ?_, ?_⟩
  · exact (isFibrant_iff_of_isTerminal d.p terminalIndexIsTerminal).2
      ((fibration_iff _).2 d.hp.1)
  · intro x y
    change cofibrations V (jC.map x y ≫ d.i.map (jC.obj x) (jC.obj y))
    have : IsIso (jC.map x y) := inferInstanceAs (IsIso (eqToHom
      (EnrichedCoproducts.hom_same (twoIndices C D) ⟨.left⟩ x y).symm))
    exact RespectsIso.precomp _ _ _ (localCof d.i d.hi _ _)
  · intro x y
    change cofibrations V (jD.map x y ≫ d.i.map (jD.obj x) (jD.obj y))
    have : IsIso (jD.map x y) := inferInstanceAs (IsIso (eqToHom
      (EnrichedCoproducts.hom_same (twoIndices C D) ⟨.right⟩ x y).symm))
    exact RespectsIso.precomp _ _ _ (localCof d.i d.hi _ _)
  · intro x y
    have hw := hom_trivialFibration_of_catTrivialFibration i hgen hcat d.p d.hp x y
    have hg : d.p.map x y = terminal.from (x ⟶[V] y) := terminalIsTerminal.hom_ext _ _
    exact hg ▸ hw

end Factorization

section ArbitraryEquivalence

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
  [IsLocallyPresentable.{w} A] (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
  (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
  (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
  (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)

private theorem homotopyEssSurj_of_enrichedWeakEquivalence {X Y : CatV} (f : X ⟶ Y)
    (hf : enrichedWeakEquivalences V f) : HomotopyEssSurj f := by
  unfold HomotopyEssSurj
  intro y
  obtain ⟨x, ⟨e⟩⟩ := hf.2.mem_essImage y
  exact ⟨x, ⟨e⟩⟩

include T S hV hT hI hJ in
private theorem localizedRestriction_isEquivalence_of_enrichedWeakEquivalence_of_localCof
    {X Y : CatV} (f : X ⟶ Y)
    (hf : enrichedWeakEquivalences V f) (h : ∀ x y, cofibrations V (f.map x y)) :
    (localizedRestriction (A := A) f).IsEquivalence :=
  localizedRestriction_isEquivalence_of_locallyTrivialCofibration T S f I J hV hT hI hJ
    (homotopyEssSurj_of_enrichedWeakEquivalence f hf)
    (fun x y ↦ ⟨h x y, (weakEquivalence_iff _).1 (hf.1 x y)⟩)

variable [IsLocallyPresentable.{w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]
  [M : ModelCategory (EnrichedModel.Enr (V := V))]
  {K : Type w} {U W : K → V} (i : ∀ k, U k ⟶ W k)
  (hgen : weakSaturation.{w} (ofHoms i) = cofibrations V)
  (hcat : @cofibrations (EnrichedModel.Enr (V := V)) _ M.categoryWithCofibrations =
    weakSaturation.{w} (sourceCofibrationGenerators i))
  (monoCof : ∀ ⦃X Y : V⦄ (f : X ⟶ Y) [Mono f], cofibrations V f)
  (prodCof : ∀ ⦃X Y X' Y' : V⦄ (f : X ⟶ Y) (g : X' ⟶ Y'),
    cofibrations V f → cofibrations V g → cofibrations V (prod.map f g))

include T S hV hT hI hJ hgen hcat monoCof prodCof in
/-- The arbitrary-equivalence reduction in A.3.3.8, using the original assertion
of A.3.2.5 that enriched cofibrations are homwise cofibrations. The graph is taken
in the product with the contractible index obtained by factoring the coproduct
map as a cofibration followed by a trivial fibration. -/
theorem localizedRestriction_isEquivalence_of_enrichedWeakEquivalence
    (localCof : ∀ ⦃X Y : CatV⦄ (f : X ⟶ Y), cofibrations CatV f →
      ∀ x y, cofibrations V (f.map x y))
    {C D : CatV} (f : C ⟶ D) (hf : enrichedWeakEquivalences V f) :
    (localizedRestriction (A := A) f).IsEquivalence := by
  obtain ⟨E, jC, jD, _, hsC, _, hE⟩ := exists_contractibleIndexSpan i hgen hcat C D localCof
  let p := indexFst D E
  let g := indexPair f jC
  let s := indexPair (𝟙 D) jD
  have hp : enrichedWeakEquivalences V p := indexFst_weakEquivalence D E jD hE
  have hpg : g ≫ p = f := indexPair_fst f jC
  have hps : s ≫ p = 𝟙 D := indexPair_fst (𝟙 D) jD
  have hg : enrichedWeakEquivalences V g :=
    enrichedWeakEquivalence_cancel_g g p hp (hpg ▸ hf)
  have hs : enrichedWeakEquivalences V s :=
    enrichedWeakEquivalence_cancel_g s p hp
      (hps ▸ enrichedWeakEquivalences_containsIsomorphisms (V := V) (𝟙 D) inferInstance)
  apply localizedRestriction_isEquivalence_of_section f g p s hpg hps
  · exact localizedRestriction_isEquivalence_of_enrichedWeakEquivalence_of_localCof T S I J
      hI hJ hV hT g hg (indexPair_homCofibration monoCof prodCof f jC hsC)
  · exact localizedRestriction_isEquivalence_of_enrichedWeakEquivalence_of_localCof T S I J
      hI hJ hV hT s hs (indexSection_homCofibration monoCof jD)

end ArbitraryEquivalence

section GeneratedIndexModel

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
  [IsLocallyPresentable.{w} A] [IsLocallyPresentable.{w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]
  [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}]
  (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
  (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
  {K : Type w} {U W : K → V} (i : ∀ k, U k ⟶ W k) (Jv : MorphismProperty V) [IsSmall.{w} Jv]

omit [(weakEquivalences V).IsMonoidal] in
include T S in
/-- HTT Proposition A.3.3.8 for the original enriched diagrams, with the
cofibrancy of all enriching objects (invoked by A.3.2.17 in the printed proof)
stated explicitly. The two adjunctions use the literal enriched restriction of
A.3.3.7. The common localization uses objectwise weak equivalences. -/
theorem enrichedDiagramRestrictionQuillenEquivalences
    (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
    (hgen : weakSaturation.{w} (ofHoms i) = cofibrations V) (hJv : Jv.rlp = fibrations V)
    (hpush : ∀ P Q : Arrow V, Cofibration P.hom → Cofibration Q.hom →
      Cofibration (P □ Q).hom)
    (hleft : ∀ P Q : Arrow V, Cofibration P.hom → Cofibration Q.hom →
      WeakEquivalence P.hom → WeakEquivalence (P □ Q).hom)
    (hright : ∀ P Q : Arrow V, Cofibration P.hom → Cofibration Q.hom →
      WeakEquivalence Q.hom → WeakEquivalence (P □ Q).hom)
    (monoCof : ∀ ⦃X Y : V⦄ (f : X ⟶ Y) [Mono f], cofibrations V f)
    (prodCof : ∀ ⦃X Y X' Y' : V⦄ (f : X ⟶ Y) (g : X' ⟶ Y'),
      cofibrations V f → cofibrations V g → cofibrations V (prod.map f g)) :
    letI := weakEquivalences_isMonoidal_of_pushoutProduct hV hleft hright
    ∀ ⦃C D : CatV⦄ (f : C ⟶ D), enrichedWeakEquivalences V f →
      (localizedRestriction (A := A) f).IsEquivalence ∧
        OriginalDiagramQuillenEquivalences T S f := by
  let := weakEquivalences_isMonoidal_of_pushoutProduct hV hleft hright
  intro C D f hf
  obtain ⟨_, _, M, _, hc, _, _, _⟩ :=
    exists_enrichedModelCategory i Jv hgen hJv hV hpush hleft hright
  let := M
  have hLocal : ∀ ⦃X Y : CatV⦄ (g : X ⟶ Y), cofibrations CatV g →
      ∀ x y, cofibrations V (g.map x y) := by
    intro X Y g hg x y
    let : Cofibration g := (cofibration_iff g).2 hg
    exact (cofibration_iff _).1
      (cofibration_hom_of_enrichedCofibration hV hpush i hgen hc g x y)
  have he := localizedRestriction_isEquivalence_of_enrichedWeakEquivalence T S I J
    hI hJ hV hT i hgen hc monoCof prodCof hLocal f hf
  exact ⟨he, exists_originalDiagramQuillenEquivalences_of_localizedRestriction
    T S f hV hT I J hI hJ he⟩

end GeneratedIndexModel

end HigherToposTheory.EnrichedFunctorCategory
