module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerAccessibility
public import HigherToposTheory.Chapter1.LocalEquivalenceMappingFibrations
public import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import all HigherToposTheory.Chapter1.LocalEquivalenceMappingFibrations
import all HigherToposTheory.Chapter1.LabeledResolutionLatchingLifts
import all HigherToposTheory.Chapter1.DiagramModelPostcomposition

/-!
# Weak saturation for the presentation in HTT A.3.6.15

Only the source of the Quillen adjunction is simplicial. To recognize the
inverse image of weak equivalences along the derived left adjoint, test
mapping spaces into the right adjoint images of fibrant objects. The
boundary induction below does not assume that the adjunction is enriched.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u s v w v' w'

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

attribute [local instance] kanQuillenModelCategory

variable {M : Type v} [Category.{w} M] [ModelCategory M]
  {N : Type v'} [Category.{w'} N] [ModelCategory N] [EnrichedOrdinaryCategory SSet.{s} N]
  {L : N ⥤ M} {G : M ⥤ N} {adj : L ⊣ G} (q : IsQuillenAdjunction adj)
  (T : SimplicialTensorCotensor (C := N)) (hT : T.IsModelCompatible)

include q hT in
private theorem map_tensorSimplex {A B : N} [IsCofibrant A] [IsCofibrant B]
    (i : A ⟶ B) [WeakEquivalence (L.map i)] (n : ℕ) :
    WeakEquivalence (L.map ((T.tensor.map i).app Δ[n])) := by
  have hc (X : N) [IsCofibrant X] (K : SSet.{s}) : IsCofibrant ((T.tensor.obj X).obj K) := by
    let := T.cofibration_tensorParameter hT.1 X (initial.to K)
    exact (isCofibrant_iff_of_isInitial _ (initialIsInitial.isInitialObj (T.tensor.obj X) _)).2 this
  let := hc A Δ[n]
  let := hc B Δ[n]
  let := hc A Δ[0]
  let := hc B Δ[0]
  have e := L.congr_map (T.tensorPointIso_inv_naturality i)
  rw [L.map_comp, L.map_comp] at e
  let := weakEquivalence_of_precomp_of_fac e
  let := T.weakEquivalence_simplexProjection hT A n
  let := T.weakEquivalence_simplexProjection hT B n
  let := q.map_weakEquivalence_of_cofibrant (T.simplexProjection A n)
  let := q.map_weakEquivalence_of_cofibrant (T.simplexProjection B n)
  have e' := L.congr_map ((T.tensor.map i).naturality
    (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{s})))
  rw [L.map_comp, L.map_comp] at e'
  exact weakEquivalence_of_postcomp_of_fac e'.symm

include q hT in
/-- If `L i` is trivial, so is the image of every pushout-product with a
simplicial mono, provided `i` is a cofibration between cofibrant objects. -/
theorem map_pushoutProduct_of_cofibrant {A B : N} [IsCofibrant A]
    (i : A ⟶ B) [Cofibration i] [WeakEquivalence (L.map i)]
    {K H : SSet.{s}} (j : K ⟶ H) [Mono j] :
    trivialCofibrations M (L.map (T.pushoutProduct i j)) := by
  let := adj.isLeftAdjoint
  let := isCofibrant_of_cofibration i
  have hb (n : ℕ) : trivialCofibrations M (L.map (T.pushoutProduct i (boundary.{s} n).ι)) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hk : trivialCofibrations M (L.map ((T.tensor.map i).app (boundary n))) := by
        rw [← fibrations_llp]
        intro X Y p hp
        let t := Functor.PullbackObjObj.ofHasPullback (eHomFunctor SSet.{s} N) i (G.map p)
        let a := (⊥ : (boundary.{s} n : SSet).Subcomplex).ι
        let b := Functor.PushoutObjObj.ofIsInitialRight T.tensor i a Subcomplex.isInitialBot
        apply (adj.hasLiftingProperty_iff _ _).2
        apply (T.tensorHom.hasLiftingProperty_iff b t).2
        apply LabeledSimplicialResolution.bounded_lift a t.π n
        intro m hm
        exact (T.hasLiftingProperty_mappingComparison i (boundary m).ι (G.map p)).1
          ((adj.hasLiftingProperty_iff _ _).1 (hasLiftingProperty_of_wfs _ _ (ih m hm) hp))
      let P := Functor.PushoutObjObj.ofHasPushout T.tensor i (boundary n).ι
      have hh : trivialCofibrations M (L.map P.inr) :=
        (trivialCofibrations M).of_isPushout (P.isPushout.flip.map L) hk
      refine ⟨q.map_cofibration _ ((cofibration_iff _).1 (hT.1 i _ inferInstance inferInstance)), ?_⟩
      apply (weakEquivalences M).of_precomp (L.map P.inr) (L.map P.ι) hh.2
      rw [← L.map_comp, P.inr_ι]
      exact (weakEquivalence_iff _).1 (map_tensorSimplex q T hT i n)
  rw [← fibrations_llp]
  intro X Y p hp
  apply (adj.hasLiftingProperty_iff _ _).2
  apply (T.hasLiftingProperty_mappingComparison i j (G.map p)).2
  suffices h : (monomorphisms SSet.{s}).rlp
      (SimplicialTensorCotensor.mappingComparison i (G.map p)) from h j inferInstance
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact (T.hasLiftingProperty_mappingComparison i (boundary n).ι (G.map p)).1
    ((adj.hasLiftingProperty_iff _ _).1 (hasLiftingProperty_of_wfs _ _ (hb n) hp))

private theorem pre_rlp_iff {A B X Z : N} (i : A ⟶ B) (p : X ⟶ Z) (hz : IsTerminal Z) :
    (monomorphisms SSet.{s}).rlp (eHomWhiskerRight SSet i X) ↔
      ∀ ⦃K H : SSet.{s}⦄ (j : K ⟶ H), Mono j →
        HasLiftingProperty i (T.cotensorComparison j p) := by
  let P := Functor.PullbackObjObj.ofHasPullback (eHomFunctor SSet.{s} N) i p
  let : IsIso P.fst := P.isPullback.isIso_fst_of_isIso
    (isIso_of_isTerminal (mappingInTerminal T B hz) (mappingInTerminal T A hz) _)
  let e₀ := asIso P.fst
  let e : Arrow.mk P.π ≅ Arrow.mk (eHomWhiskerRight SSet i X) :=
    Arrow.isoMk (Iso.refl _) e₀ ((Category.id_comp _).trans P.π_fst.symm)
  rw [← (monomorphisms SSet.{s}).rlp.arrow_mk_iso_iff e]
  exact ⟨fun _h _ _ j hj ↦ (T.hasLiftingProperty_cotensorComparison i j p).1
    ((T.hasLiftingProperty_mappingComparison i j p).2 (_h j hj)),
    fun _h _ _ j hj ↦ (T.hasLiftingProperty_mappingComparison i j p).1
      ((T.hasLiftingProperty_cotensorComparison i j p).2 (_h j hj))⟩

include q hT in
private theorem pre_rightAdjoint_rlp {A B : N} [IsCofibrant A] (i : A ⟶ B)
    [Cofibration i] [WeakEquivalence (L.map i)] (Y : M) [IsFibrant Y] :
    (monomorphisms SSet.{s}).rlp (eHomWhiskerRight SSet i (G.obj Y)) := by
  let := adj.isRightAdjoint
  apply (pre_rlp_iff T i (G.map (terminal.from Y)) (terminalIsTerminal.isTerminalObj G _)).2
  intro K H j _
  apply (T.hasLiftingProperty_cotensorComparison i j _).1
  apply (adj.hasLiftingProperty_iff _ _).1
  exact hasLiftingProperty_of_wfs _ _ (map_pushoutProduct_of_cofibrant q T hT i j) (mem_fibrations _)

include hT in
private theorem lifting_of_pre_rlp {A B X Y : N} (i : A ⟶ B) [Cofibration i]
    (p : X ⟶ Y) [Fibration p]
    (hx : (monomorphisms SSet.{s}).rlp (eHomWhiskerRight SSet i X))
    (hy : (monomorphisms SSet.{s}).rlp (eHomWhiskerRight SSet i Y)) :
    HasLiftingProperty i p := by
  let P := Functor.PullbackObjObj.ofHasPullback (eHomFunctor SSet.{s} N) i p
  let : WeakEquivalence (((eHomFunctor SSet.{s} N).map i.op).app X) := weakOfRlp hx
  let : WeakEquivalence P.fst := weakOfRlp
    ((monomorphisms SSet.{s}).rlp.of_isPullback P.isPullback.flip hy)
  let : Fibration P.π := mappingComparison_fibration T hT i p
  let : WeakEquivalence P.π := weakEquivalence_of_postcomp_of_fac P.π_fst
  have hπ := (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration P.π).2
    (mem_weakEquivalences P.π)
  let a := initial.to (Δ[0] : SSet.{s})
  let b := Functor.PushoutObjObj.ofIsInitialRight T.tensor i a initialIsInitial
  let : HasLiftingProperty ((T.tensor.map i).app Δ[0]) p :=
    (T.tensorHom.hasLiftingProperty_iff b P).2 (hπ a inferInstance)
  exact HasLiftingProperty.of_arrow_iso_left
    (Arrow.isoMk (T.tensorPointIso A).symm (T.tensorPointIso B).symm
      (T.tensorPointIso_inv_naturality i)).symm p

private theorem weakEquivalence_of_fibrant_lifts {X Y : M} (f : X ⟶ Y)
    (h : ∀ ⦃U V : M⦄ (p : U ⟶ V) [Fibration p] [IsFibrant V], HasLiftingProperty f p) :
    WeakEquivalence f := by
  let d := factorizationData (trivialCofibrations M) (fibrations M) (terminal.from Y)
  let : IsFibrant d.Z := (isFibrant_iff _).2 (by
    rw [show terminal.from d.Z = d.p from terminal.hom_ext _ _]; infer_instance)
  let e := factorizationData (trivialCofibrations M) (fibrations M) (f ≫ d.i)
  let := h e.p
  let sq : CommSq e.i f e.p d.i := ⟨e.fac⟩
  let Q := (weakEquivalences M).Q
  have h₁ : IsIso (Q.map f ≫ Q.map sq.lift) := by
    rw [← Q.map_comp, sq.fac_left]
    exact Localization.inverts _ _ _ e.hi.2
  have h₂ : IsIso (Q.map sq.lift ≫ Q.map e.p) := by
    rw [← Q.map_comp, sq.fac_right]
    exact Localization.inverts _ _ _ d.hi.2
  let r := inv (Q.map f ≫ Q.map sq.lift) ≫ Q.map f
  let s := Q.map e.p ≫ inv (Q.map sq.lift ≫ Q.map e.p)
  have hr : r ≫ Q.map sq.lift = 𝟙 _ := by rw [show r = _ from rfl, Category.assoc, IsIso.inv_hom_id]
  have hs : Q.map sq.lift ≫ s = 𝟙 _ := by rw [show s = _ from rfl, ← Category.assoc, IsIso.hom_inv_id]
  have hrs : r = s := by rw [← Category.comp_id r, ← hs, ← Category.assoc, hr, Category.id_comp]
  let : IsIso (Q.map sq.lift) := ⟨s, hs, hrs ▸ hr⟩
  exact (weakEquivalence_iff_localization_isIso f).2 ((isIso_comp_right_iff _ (Q.map sq.lift)).1 h₁)

/-- The class tested on the original homotopy category by right adjoint
images of fibrant objects. It uses no simplicial structure on `M`. -/
@[expose] def presentationTests : MorphismProperty (weakEquivalences N).Localization :=
  fun _ _ f ↦ ∀ (Y : M) [IsFibrant Y],
    letI := q.isFibrant_obj Y
    IsIso ((derivedMappingInto T hT (G.obj Y)).map f.op)

include q hT in
private theorem map_weakEquivalence_iff_tests {A B : N} [IsCofibrant A]
    (i : A ⟶ B) [Cofibration i] :
    WeakEquivalence (L.map i) ↔ presentationTests q T hT ((weakEquivalences N).Q.map i) := by
  let := isCofibrant_of_cofibration i
  have ht (Y : M) [IsFibrant Y] :
      letI := q.isFibrant_obj Y
      IsIso ((derivedMappingInto T hT (G.obj Y)).map ((weakEquivalences N).Q.map i).op) ↔
        (monomorphisms SSet.{s}).rlp (eHomWhiskerRight SSet i (G.obj Y)) := by
    let := q.isFibrant_obj Y
    let : Fibration (eHomWhiskerRight SSet i (G.obj Y)) := pre_fibration T hT i
    exact (isIso_derivedMappingInto_map_iff T hT _ _).trans
      (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).symm
  constructor
  · intro _ Y _
    exact (ht Y).2 (pre_rightAdjoint_rlp q T hT i Y)
  intro h
  apply weakEquivalence_of_fibrant_lifts
  intro U V p _ _
  let := isFibrant_of_fibration p
  let : Fibration (G.map p) := (fibration_iff _).2 (q.map_fibration_right p (mem_fibrations p))
  exact (adj.hasLiftingProperty_iff i p).2
    (lifting_of_pre_rlp T hT i (G.map p) ((ht U).1 (h U)) ((ht V).1 (h V)))

variable [IsLocallyPresentable.{u} N] {I : MorphismProperty N} [IsSmall.{u} I]
  (hI : I.rlp = trivialFibrations N)

/-- The localization class for Smith recognition agrees on *every* map
with the class in the derived mapping-space criterion of HTT A.3.7.1. -/
theorem presentationEquivalences_iff_derivedLocal {A B : N} (i : A ⟶ B) :
    presentationEquivalences hI L i ↔ IsDerivedLocalEquivalence T hT
      (presentationTests q T hT) ((weakEquivalences N).Q.map i) := by
  let a := (cofProjection hI).app A
  let := cofReplacement_cofibrant hI A
  let : WeakEquivalence a := (cofProjection_trivial hI A).2
  let d := factorizationData (cofibrations N) (trivialFibrations N) (a ≫ i)
  let := isCofibrant_of_cofibration d.i
  let W := presentationEquivalences hI L
  let : W.HasTwoOutOfThreeProperty := by unfold W presentationEquivalences; infer_instance
  have ha : W a := le_presentationEquivalences q hI _ (mem_weakEquivalences _)
  have hb : W d.p := le_presentationEquivalences q hI _ d.hp.2
  have e : W i ↔ W d.i :=
    ⟨fun hi ↦ W.of_postcomp _ _ hb (by rw [d.fac]; exact W.comp_mem _ _ ha hi),
     fun hi ↦ W.of_precomp _ _ ha (by rw [← d.fac]; exact W.comp_mem _ _ hi hb)⟩
  refine (e.trans ((presentationEquivalences_iff_of_cofibrant q hI d.i).trans
    (map_weakEquivalence_iff_tests q T hT d.i))).trans ?_
  constructor
  · intro h X _ hX
    apply (isIso_derivedMappingInto_map_iff_of_replacement T hT i d.i a d.p d.fac X).2
    exact hX _ h
  intro h Y _
  let := q.isFibrant_obj Y
  apply (isIso_derivedMappingInto_map_iff_of_replacement T hT i d.i a d.p d.fac (G.obj Y)).1
  exact h _ (fun _ _ _ hf ↦ hf Y)

include q hT in
/-- The new trivial cofibrations are a left lifting class. -/
theorem presentationEquivalences_llp_rlp (hP : IsLeftProper N) :
    let C := cofibrations N ⊓ presentationEquivalences hI L
    C = C.rlp.llp := by
  let W := presentationEquivalences hI L
  let C := cofibrations N ⊓ W
  refine le_antisymm (le_llp_rlp _) ?_
  intro A B i hi
  have hc : cofibrations N i := by
    rw [← trivialFibrations_llp, ← cofibrations_rlp]
    exact antitone_llp (antitone_rlp (show C ≤ cofibrations N from inf_le_left)) _ hi
  let := (cofibration_iff _).2 hc
  let S := presentationTests q T hT
  refine ⟨hc, (presentationEquivalences_iff_derivedLocal q T hT hI i).2
    ((isDerivedLocalEquivalence_iff_mapping_trivialKanFibration T hT hP S i).2 ?_)⟩
  intro X _ hx
  apply (pre_rlp_iff T i (terminal.from X) terminalIsTerminal).2
  intro K H j hj
  apply hi
  intro D E f hf
  let := (cofibration_iff _).2 hf.1
  have hd := (presentationEquivalences_iff_derivedLocal q T hT hI f).1 hf.2
  have hr := (isDerivedLocalEquivalence_iff_mapping_trivialKanFibration T hT hP S f).1 hd X hx
  exact (pre_rlp_iff T f (terminal.from X) terminalIsTerminal).1 hr j hj

include q hT in
/-- The local objects are allowed to be large; this argument does not
increase the universe of the transfinite compositions. -/
theorem presentationEquivalences_weaklySaturated (hP : IsLeftProper N) :
    IsWeaklySaturated.{u} (cofibrations N ⊓ presentationEquivalences hI L) := by
  rw [presentationEquivalences_llp_rlp q T hT hI hP]
  exact isWeaklySaturated_llp _

end

section

variable {M : Type v} [Category.{u} M] [ModelCategory M] [IsLocallyPresentable.{u} M]
  {N : Type w} [Category.{u} N] [ModelCategory N] [IsLocallyPresentable.{u} N]
  [EnrichedOrdinaryCategory SSet.{s} N]
  {L : N ⥤ M} {G : M ⥤ N} {adj : L ⊣ G} (q : IsQuillenAdjunction adj)
  {I : MorphismProperty N} [IsSmall.{u} I] (hI : I.rlp = trivialFibrations N)
  {D J : MorphismProperty M} [IsSmall.{u} D] [IsSmall.{u} J]
  (hD : D.rlp = trivialFibrations M) (hJ : J.rlp = fibrations M)
  (T : SimplicialTensorCotensor (C := N)) (hT : T.IsModelCompatible)

include q hD hJ hT in
/-- Localize a homotopically surjective Quillen adjunction from a left
proper simplicial source. No Smith hypotheses on the derived class remain. -/
theorem exists_localizedQuillenEquivalence_of_simplicial (hP : IsLeftProper N)
    (hs : HomotopicallySurjective hI adj) :
    let C := cofibrations N
    let W := presentationEquivalences hI L
    ∃ m : ModelCategory N, letI := m
      IsLeftProper N ∧ cofibrations N = C ∧ weakEquivalences N = W ∧
      I.rlp = trivialFibrations N ∧ (∃ R : MorphismProperty N, IsSmall.{u} R ∧ R.rlp = fibrations N) ∧
      ∃ q' : IsQuillenAdjunction adj, q'.WeakEquivalenceCriterion :=
  exists_localizedQuillenEquivalence_of_generators q hI hD hJ hP hs
    (presentationEquivalences_weaklySaturated q T hT hI hP)

end

end HigherToposTheory.WeakExponentialLimit
