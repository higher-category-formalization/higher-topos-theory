module

public import HigherToposTheory.Chapter7.StrictLocalLifting
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Local horn lifting on a small ordinary site

A map with covering-sieve lifts against horns lifts locally against every finite anodyne
extension. The proof uses the Book's path poset and conservative Boolean localization.
Finite test squares commute with Boolean localization, where epimorphisms of sheaves of
sets are surjective on sections.

The horn hypothesis is the local fibration condition of
[Dugger–Hollander–Isaksen, §3](https://arxiv.org/abs/math/0205027).
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.StrictLocalLifting

open LocalModelStructure

/-- The DHI local fibration condition, using the Book's covering-sieve lifting predicate. -/
abbrev LocalHornLifts {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    {F G : Cᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G) : Prop :=
  ∀ (n : ℕ) (k : Fin (n + 2)), LocallyLift J (SSet.horn (n + 1) k).ι f

private theorem locallyLift_iff_pathTopology {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {F G : Cᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G)
    {K L : SSet.{u}} (i : K ⟶ L) :
    LocallyLift J i f ↔
      LocallyLift (pathTopology J) i (Functor.whiskerLeft (pathEndpoint (C := C)).op f) := by
  rw [locallyLift_iff, locallyLift_iff]
  constructor
  · intro hf p a b w q hq
    have hS := J.pullback_stable (pathEndpoint.map (homOfLE hq)) (hf p.1 a b w)
    refine J.superset_covering ?_ hS
    intro d g hg
    let r := q.extend g
    have hrq : r ≤ q := q.extend_le g
    have he := pathEndpoint_extend q g
    have hcomp : pathEndpoint.map (homOfLE (hrq.trans hq)) =
        g ≫ pathEndpoint.map (homOfLE hq) := by
      rw [show homOfLE (hrq.trans hq) = homOfLE hrq ≫ homOfLE hq from rfl,
        pathEndpoint.map_comp, he]
      rfl
    refine ⟨d, 𝟙 d, g, ⟨r, hrq, ?_, rfl, ?_⟩, Category.id_comp g⟩
    · change (generalStrictLiftSieve f i a b) (pathEndpoint.map (homOfLE (hrq.trans hq)))
      rwa [hcomp]
    · change 𝟙 (pathEndpoint.obj r) ≫ pathEndpoint.map (homOfLE hrq) = g
      exact (Category.id_comp _).trans he
  · intro hf c a b w
    let p : PathPoset C := ⟨c, .nil c⟩
    refine J.superset_covering ?_ (hf p a b w p le_rfl)
    intro d g hg
    obtain ⟨e, j, k, ⟨r, hrp, hrS, he, hk⟩, rfl⟩ := hg
    subst he
    apply (generalStrictLiftSieve f i a b).downward_closed ?_ j
    rw [eqToHom_refl] at hk
    change 𝟙 (pathEndpoint.obj r) ≫ pathEndpoint.map (homOfLE hrp) = k at hk
    rw [Category.id_comp] at hk
    rw [← hk]
    exact hrS

private theorem locallyLift_iff_boolLoc {P : Type u} [PartialOrder P]
    (J : GrothendieckTopology P) {F G : Pᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G)
    {K L : SSet.{u}} [K.Finite] [L.Finite] (i : K ⟶ L) :
    LocallyLift J i f ↔ ∀ b : BoolTarget J,
      HasLiftingProperty i (((sShvToPSh _).map ((boolLocSimplicial J).map f)).app (op b)) := by
  let Φ := boolLoc J
  let p := (boolLocSimplicial J).map f
  obtain ⟨e, he⟩ := exists_iso_sqPresheafComparison Φ i f
  change Φ.map (liftToSq i f) ≫ e.hom =
    homPresheafComparison Φ L F ≫ evalLiftToSq i p at he
  let l := evalLiftToSq i p
  have hEpi : Epi (Φ.map (liftToSq i f)) ↔ Epi l := by
    have : IsIso (homPresheafComparison Φ L F) :=
      inferInstanceAs (IsIso (homPresheafComparison (boolLoc J) L F))
    rw [← epi_comp_iff_of_isIso _ e.hom, he]
    exact epi_comp_iff_of_epi _ _
  rw [LocallyLift, isLocallySurjective_iff_epi_boolLoc, hEpi]
  constructor
  · intro h b
    refine ⟨fun {a d} sq ↦ ⟨?_⟩⟩
    obtain ⟨t, ht⟩ := surjective_app_of_epi l b ⟨⟨a, d⟩, sq.w.symm⟩
    exact ⟨t, congrArg (fun s ↦ s.1.1) ht, congrArg (fun s ↦ s.1.2) ht⟩
  · intro h
    have : Presheaf.IsLocallySurjective (boolTopology J) l.hom := by
      apply Presheaf.isLocallySurjective_of_surjective
      intro b s
      obtain ⟨b⟩ := b
      obtain ⟨⟨a, d⟩, w⟩ := s
      have sq : CommSq a i (((sShvToPSh _).map p).app (op b)) d := ⟨w.symm⟩
      have hsq : sq.HasLift := (h b).sq_hasLift sq
      exact ⟨sq.lift, Subtype.ext (Prod.ext sq.fac_left sq.fac_right)⟩
    exact Sheaf.epi_of_isLocallySurjective l

section BooleanTests

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

private noncomputable abbrev booleanPresheaf :
    (Cᵒᵖ ⥤ SSet.{u}) ⥤ ((BoolTarget (pathTopology J))ᵒᵖ ⥤ SSet.{u}) :=
  (Functor.whiskeringLeft _ _ _).obj (pathEndpoint (C := C)).op ⋙
    boolLocSimplicial (pathTopology J) ⋙ sShvToPSh _

private theorem locallyLift_iff_booleanPresheaf
    {F G : Cᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G)
    {K L : SSet.{u}} [K.Finite] [L.Finite] (i : K ⟶ L) :
    LocallyLift J i f ↔
      ∀ b : BoolTarget (pathTopology J),
        HasLiftingProperty i (((booleanPresheaf J).map f).app (op b)) :=
  (locallyLift_iff_pathTopology J f i).trans (locallyLift_iff_boolLoc _ _ i)

private theorem fibration_booleanPresheaf
    {F G : Cᵒᵖ ⥤ SSet.{u}} {f : F ⟶ G} (hf : LocalHornLifts J f)
    (b : (BoolTarget (pathTopology J))ᵒᵖ) :
    Fibration (((booleanPresheaf J).map f).app b) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  exact (locallyLift_iff_booleanPresheaf J f _).1 (hf n k) b.unop

/-- A local fibration over a locally fibrant target is a local equivalence exactly when
it has strict covering-sieve lifts for all boundaries. -/
theorem strictLocalAcyclic_iff_isLocalEquivalence_of_localHornLifts
    {F G : Cᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G) (hf : LocalHornLifts J f)
    (hG : LocalHornLifts J (terminal.from G)) :
    StrictLocalAcyclic J f ↔ IsLocalEquivalence J f := by
  let := kanQuillenModelCategory.{u}
  let B := BoolTarget (pathTopology J)
  let Φ := booleanPresheaf J
  have hFib (b : Bᵒᵖ) : Fibration ((Φ.map f).app b) := fibration_booleanPresheaf J hf b
  have hKanG (b : Bᵒᵖ) : ((Φ.obj G).obj b).KanComplex := by
    let ev := (evaluation Bᵒᵖ SSet.{u}).obj b
    have ht := IsTerminal.isTerminalObj Φ _ (terminalIsTerminal (C := Cᵒᵖ ⥤ SSet.{u}))
    have htb := IsTerminal.isTerminalObj ev _ ht
    let e := htb.uniqueUpToIso (terminalIsTerminal (C := SSet.{u}))
    have h₁ : Fibration ((Φ.map (terminal.from G)).app b) :=
      fibration_booleanPresheaf J hG b
    have h₂ : Fibration e.hom := by
      rw [SSet.modelCategoryQuillen.fibration_iff]
      exact MorphismProperty.of_isIso _ _
    have he : (Φ.map (terminal.from G)).app b ≫ e.hom =
        terminal.from ((Φ.obj G).obj b) := Subsingleton.elim _ _
    have : Fibration (terminal.from ((Φ.obj G).obj b)) := he ▸ inferInstance
    exact this
  have hKanF (b : Bᵒᵖ) : ((Φ.obj F).obj b).KanComplex := by
    have := hKanG b
    have := hFib b
    exact isFibrant_of_fibration ((Φ.map f).app b)
  have hEq : IsLocalEquivalence J f ↔
      IsLocalEquivalence (boolTopology (pathTopology J)) (Φ.map f) :=
    (isLocalEquivalence_iff_pathTopology J f).trans
      (isLocalEquivalence_iff_boolLocSimplicial _ _)
  have hStrict : StrictLocalAcyclic J f ↔
      StrictLocalAcyclic (boolTopology (pathTopology J)) (Φ.map f) := by
    let p := (boolLocSimplicial (pathTopology J)).map
      (Functor.whiskerLeft (pathEndpoint (C := C)).op f)
    change StrictLocalAcyclic J f ↔
      StrictLocalAcyclic (frameTopology B) ((sShvToPSh B).map p)
    rw [strictLocalAcyclic_iff (frameTopology B), ←
      isPointwiseTrivialFibration_iff_hasLocalSimplicialLifts p]
    constructor
    · intro h b _ _ _ hi
      obtain ⟨n⟩ := hi
      exact (locallyLift_iff_booleanPresheaf J f _).1 (h n) b
    · intro h n
      exact (locallyLift_iff_booleanPresheaf J f _).2
        (fun b ↦ h b _ (SSet.modelCategoryQuillen.boundary_ι_mem_I n))
  exact hStrict.trans ((strictLocalAcyclic_iff _ _).trans
    (isLocalEquivalence_iff_hasLocalSimplicialLifts _ _ hKanF hKanG hFib).symm) |>.trans hEq.symm

end BooleanTests

/-- Covering-sieve horn lifts suffice for every anodyne map of finite simplicial sets. -/
theorem localLift_finite_anodyne {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    {F G : Cᵒᵖ ⥤ SSet.{u}} {f : F ⟶ G} (hf : LocalHornLifts J f)
    {K L : SSet.{u}} [K.Finite] [L.Finite] (i : K ⟶ L) (hi : anodyneExtensions i) :
    LocallyLift J i f := by
  let := kanQuillenModelCategory.{u}
  apply (locallyLift_iff_booleanPresheaf J f i).2
  intro b
  exact hi _ ((HomotopicalAlgebra.fibration_iff _).1 (fibration_booleanPresheaf J hf (op b)))

end HigherToposTheory.StrictLocalLifting
