module

public import HigherToposTheory.Chapter6.ColimitCompletion.EssentialImage
public import HigherToposTheory.Chapter6.ColimitCompletion.IndEquivalence
public import HigherToposTheory.Chapter6.ColimitCompletion.GeneratorColimits
public import HigherToposTheory.Chapter6.AdjunctionUniverseLift
public import HigherToposTheory.Chapter6.ColimitCompletion.AmbientInd
import HigherToposTheory.Chapter5.IndCanonicalRepresentative
public import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import all HigherToposTheory.Chapter6.ColimitCompletion.EssentialImage
import all HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter5.PresheafColimitAdjunction
import all HigherToposTheory.Chapter5.PresheafEquivalenceCriterion
import all HigherToposTheory.Chapter5.IndOrdinaryCategories

/-!
# Full faithfulness in clause (3) of HTT Lemma 6.3.4.2

[HTT Lemma 6.3.4.2 (3)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=628), April 9, 2017,
printed p. 610. Let `E` admit `κ`-small colimits. Composition with the completion `F : C → D`
gives a fully faithful functor `θ : Fun⁰(D, E) → Fun(C, E)`. The proof follows the printed one.

* `E` embeds fully faithfully in an ∞-category `E'` with small colimits by a functor preserving
  `κ`-small colimits (HTT Lemma 5.3.5.7), and `θ` for `E` is a full subfunctor of `θ` for `E'`
  (`isFullyFaithful_colimitRestriction`). So we may assume that `E` has small colimits.
* For such `E`, consider the square of the printed proof
  `Fun^L(X, E) → Fun^L(P(C), E)` over `Fun⁰(D, E) → Fun(C, E)`. Its right side is an
  equivalence (HTT Theorem 5.1.5.6) and its top side is fully faithful (HTT Proposition 5.5.4.20).
  Its left side, restriction along `D ≃ D₀ ⊆ X`, is an equivalence: under `Ind_κ(D) ≃ X`
  (`exists_isCategoricalEquivalence_ind`) this is HTT Proposition 5.3.5.10, together with the form
  of HTT Proposition 5.5.1.9 in `preservesSmallColimits_of_generators`. Hence `θ` is fully
  faithful (`isFullyFaithful_colimitRestriction_of_admitsSmallColimits`).

All functor categories are formed after lifting to the universe of `E'`.

* `smallColimitCompletionStatement`: **HTT Lemma 6.3.4.2**.
* `colimitCompletion_completionFunctor`: clauses (1)–(3) for the completion `F : C → D` of
  `ColimitCompletion.Construction`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (PreservesKappaSmallColimits IsKappaSmall
  quasicategory_ulift_iff)
open HigherToposTheory.IndAmbient (lift liftCone isColimitDiagram_liftCone_iff shrinkLiftIso
  liftCone_diagram)
open LeanFormalizations.Quasicategories (fullyFaithfulSSetULift)
open scoped Simplicial

universe u v w

namespace HigherToposTheory.ColimitCompletion

noncomputable section

/-! ### Generalities -/

section General

private theorem isFullyFaithful_of_categoricalEquivalences {X Y : SSet.{v}} {f : X ⟶ Y}
    (hf : SSet.categoricalEquivalences f) : SimplicialMap.IsFullyFaithful f :=
  ((SimplicialMap.isGeometricEquivalence_iff f).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f hf)).1

private theorem nonempty_iso_of_isFullyFaithful {X Y : SSet.{v}} {F : X ⟶ Y}
    (hF : SimplicialMap.IsFullyFaithful F) {x y : X _⦋0⦌}
    (e : HomotopyCategory.mk (F.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (F.app (op ⦋0⦌) y)) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  obtain ⟨hj⟩ := hF.ordinary
  let := hj.full
  let := hj.faithful
  exact ⟨(mapHomotopyCategory F).preimageIso e⟩

private theorem isIso_pre_app_inv {A B : SSet.{v}} (e : A ≅ B) (Q : SSet.{v}) :
    IsIso ((MonoidalClosed.pre e.inv).app Q) :=
  ⟨(MonoidalClosed.pre e.hom).app Q, by
    rw [← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id, NatTrans.id_app], by
    rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id, NatTrans.id_app]⟩

private theorem preservesKappaSmallColimits_comp {A B B' : SSet.{v}} [A.Quasicategory]
    [B.Quasicategory] [B'.Quasicategory] {κ : Cardinal.{u}} {f : A ⟶ B} {g : B ⟶ B'}
    (hf : PreservesKappaSmallColimits f κ) (hg : PreservesKappaSmallColimits g κ) :
    PreservesKappaSmallColimits (f ≫ g) κ := by
  rw [preservesKappaSmallColimits_iff_isColimitDiagram] at hf hg ⊢
  intro K hK c hc
  exact (congrArg (fun z ↦ IsColimitDiagram z) (Category.assoc c f g)).mp (hg hK _ (hf hK c hc))

private theorem preservesKappaSmallColimits_of_categoricalEquivalences {A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] {κ : Cardinal.{u}} {f : A ⟶ B}
    (hf : SSet.categoricalEquivalences f) : PreservesKappaSmallColimits f κ := by
  rw [preservesKappaSmallColimits_iff_isColimitDiagram]
  intro K _ c hc
  exact (isColimitDiagram_comp_iff_of_categoricalEquivalences hf c).2 hc

/-- Homotopic functors induce homotopic restriction functors. -/
private theorem areHomotopic_pre_app {T M : SSet.{v}} [M.Quasicategory] {ψ ψ' : T ⟶ M}
    (h : AreHomotopic ψ ψ') (Y : SSet.{v}) [Y.Quasicategory] :
    AreHomotopic ((MonoidalClosed.pre ψ).app Y) ((MonoidalClosed.pre ψ').app Y) := by
  have : SSet.coherentIso.{v}.KanComplex := coherentIso_kanComplex
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ ψ ψ').1 h
  let : ((ihom T).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  have key : ∀ (x : SSet.coherentIso.{v} _⦋0⦌) (φ : T ⟶ M),
      CartesianMonoidalCategory.lift (𝟙 T) (SSet.const x) ≫ H = φ →
      CartesianMonoidalCategory.lift (𝟙 ((ihom M).obj Y)) (SSet.const x) ≫
        curry (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst T _)
            (CartesianMonoidalCategory.snd T _ ≫ CartesianMonoidalCategory.snd _ _) ≫ H)
          (CartesianMonoidalCategory.snd T _ ≫ CartesianMonoidalCategory.fst _ _) ≫
          (ihom.ev M).app Y) = (MonoidalClosed.pre φ).app Y := by
    intro x φ hφ
    rw [← curry_natural_left, ← curry_uncurry ((MonoidalClosed.pre φ).app Y), uncurry_pre]
    congr 1
    rw [← Category.assoc, ← hφ]
    congr 1
  exact (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨_, key _ ψ h₀, key _ ψ' h₁⟩

set_option backward.isDefEq.respectTransparency false in
private theorem admitsSmallColimits_lift {B : SSet.{u + 1}} [B.Quasicategory]
    (hB : PresheafAmbient.AdmitsSmallColimits.{u} B) :
    PresheafAmbient.AdmitsSmallColimits.{u} (lift.{u+1,w}.obj B) := by
  intro K hK d
  let : (lift.{u+1,w}.obj B).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : FunctorToTypes.Small.{u+1} K := fun n ↦ _root_.small_lift.{_,u+1,u} (K.obj n)
  let J := FunctorToTypes.shrink.{u+1} K
  let e := shrinkLiftIso.{u+1,w} K
  let : FunctorToTypes.Small.{u} J := fun n ↦
    small_of_injective (f := fun x ↦ e.hom.app n (ULift.up x))
      ((e.app n).toEquiv.injective.comp ULift.up_injective)
  let ff := fullyFaithfulSSetULift.{u+1,w}
  let a : J ⟶ B := ff.preimage (e.hom ≫ d)
  have ha : lift.{u+1,w}.map a = e.hom ≫ d := ff.map_preimage _
  obtain ⟨q, hq, hc⟩ := hB a
  refine ⟨simplicialRightConeFunctor.map e.inv ≫ liftCone.{u+1,w} q, ?_,
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) _).1
      ((isColimitDiagram_liftCone_iff q).2 hc)⟩
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc,
    liftCone_diagram, hq, ha, Functor.id_map, Iso.inv_hom_id_assoc]

end General

/-- The full subcategory of functors preserving colimits of `u`-small shape. -/
def smallColimitFunctors (B Y : SSet.{v}) : ((ihom B).obj Y).Subcomplex :=
  fullSubcategory _ fun x ↦ PresheafAmbient.PreservesSmallColimits.{u}
    ((functionSpaceVertexEquiv B Y).symm (HomotopyCategory.objEquiv x))

@[simp]
theorem mem_smallColimitFunctors_obj_zero (B Y : SSet.{v}) (x : ((ihom B).obj Y) _⦋0⦌) :
    x ∈ (smallColimitFunctors.{u, v} B Y).obj (op ⦋0⦌) ↔
      PresheafAmbient.PreservesSmallColimits.{u} ((functionSpaceVertexEquiv B Y).symm x) := by
  unfold smallColimitFunctors
  rw [mem_fullSubcategory_obj_zero]
  rfl

variable {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{u}} {ι : Type u}
  {shape : ι → SSet.{u}} (cone : ∀ a, simplicialRightCone (shape a) ⟶ C) (hκ : κ.IsRegular)
  (hshape : ∀ a, HasCardinalLT (shape a).N κ)

/-- The inclusion `D ≃ D₀ ⊆ X` preserves `κ`-small colimits. -/
theorem preservesKappaSmallColimits_smallModelInclusion :
    let _ : (lift.{u, u + 1}.obj (smallModel cone hκ hshape)).Quasicategory :=
      (quasicategory_ulift_iff _).2 inferInstance
    PreservesKappaSmallColimits (smallModelInclusion cone hκ hshape) κ := by
  let _ : (lift.{u, u + 1}.obj (smallModel cone hκ hshape)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  rw [preservesKappaSmallColimits_iff_isColimitDiagram]
  intro J hJ q hq
  have := small_max_of_isKappaSmall.{u, u + 1, u} hJ
  have hqe : IsColimitDiagram (q ≫ smallModelEquiv cone hκ hshape) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences_smallModelEquiv cone hκ hshape) q).2 hq
  have h := (isColimitDiagram_comp_vertexSubcategory_ι_iff hκ
    (admitsSmallColimits_localPresheaves cone)
    (isStableUnderKappaSmallColimits_kappaColimitClosure _) hJ _).2 hqe
  exact (congrArg (fun z ↦ IsColimitDiagram z) (Category.assoc _ _ _)).mp h

/-! ### Targets with small colimits -/

section Cocomplete

variable {Y : SSet.{max (u + 1) w}} [Y.Quasicategory]

set_option maxHeartbeats 400000 in
include hκ hshape in
/-- **HTT Lemma 6.3.4.2 (3)**, full faithfulness, for a target `Y` with small colimits, after
lifting `C` and `D` to the universe of `Y`. -/
theorem isFullyFaithful_colimitRestriction_of_admitsSmallColimits
    (hY : PresheafAmbient.AdmitsSmallColimits.{u} Y) :
    SimplicialMap.IsFullyFaithful (colimitRestriction (PresheafAmbient.ambientLift.{u, w}.map
      (lift.{u, u + 1}.map (completionFunctor cone hκ hshape))) Y κ) := by
  let D := smallModel cone hκ hshape
  let X := (localPresheaves cone : SSet.{u + 1})
  let U := SSet.uliftFunctor.{w, u + 1}
  let sD := U.obj (lift.{u, u + 1}.obj D)
  let sC := U.obj (lift.{u, u + 1}.obj C)
  let sF : sC ⟶ sD := U.map (lift.{u, u + 1}.map (completionFunctor cone hκ hshape))
  let Xh := U.obj X
  let Φ := smallModelInclusion cone hκ hshape
  let Φh : sD ⟶ Xh := U.map Φ
  let I := AmbientInd.ambientInd.{u, w} D κ
  let yh : sD ⟶ I := AmbientInd.ambientIndYoneda.{u, w} D hκ
  let _ : (lift.{u, u + 1}.obj D).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let _ : (lift.{u, u + 1}.obj C).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let _ : sD.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let _ : sC.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let _ : ((ihom Xh).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let _ : ((ihom sD).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let _ : ((ihom sC).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let _ : ((ihom I).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let K0 := kappaColimitFunctors sD Y κ
  let _ : (K0 : SSet.{max (u + 1) w}).Quasicategory := fullSubcategory_quasicategory _
  let V := smallColimitFunctors.{u, max (u + 1) w} Xh Y
  let _ : (V : SSet.{max (u + 1) w}).Quasicategory := fullSubcategory_quasicategory _
  have hVι : SimplicialMap.IsFullyFaithful V.ι := isFullyFaithful_fullSubcategory_ι _
  have hsmall {K : SSet.{max (u + 1) w}} (hK : IsKappaSmall K κ) :
      FunctorToTypes.Small.{u + 1} K := small_max_of_isKappaSmall.{u, max (u + 1) w, u + 1} hK
  -- `Ind_κ(D) ≃ X`, after lifting.
  obtain ⟨FI, -, hFΦ, hFI⟩ := exists_isCategoricalEquivalence_ind cone hκ hshape
  let FIh : I ⟶ Xh := U.map FI
  have hFIh : SSet.categoricalEquivalences FIh :=
    categoricalEquivalences_uliftFunctor_map hFI.categoricalEquivalences
  obtain ⟨Ψ, hΨ₁, hΨ₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse FIh).1 hFIh
  have hΨ : AreHomotopic (FIh ≫ Ψ) (𝟙 I) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hΨ₁
  have hΨe : SSet.categoricalEquivalences Ψ :=
    (SSet.categoricalEquivalences_iff_exists_inverse Ψ).2 ⟨FIh, hΨ₂, hΨ₁⟩
  have hyF : AreHomotopic (yh ≫ FIh) Φh := by
    have h := areHomotopic_uliftFunctor_map.{u + 1, w} hFΦ
    rwa [Functor.map_comp,
      ← IndCanonicalRepresentative.indYonedaEmbedding_eq_printedIndYoneda D κ hκ] at h
  have hΦΨ : AreHomotopic (Φh ≫ Ψ) yh := by
    have h₁ := hyF.symm.comp_right Ψ
    have h₂ := hΨ.comp_left yh
    simp only [Category.assoc, Category.comp_id] at h₁ h₂
    exact h₁.trans h₂
  -- The inclusion `D → X` preserves `κ`-small colimits, and `X` has small colimits.
  have hΦh : PreservesKappaSmallColimits Φh κ :=
    preservesKappaSmallColimits_lift_map (preservesKappaSmallColimits_smallModelInclusion cone hκ hshape)
      (fun _ hK ↦ hsmall hK)
  have hXh : PresheafAmbient.AdmitsSmallColimits.{u} Xh :=
    admitsSmallColimits_lift.{u, w} (admitsSmallColimits_localPresheaves cone)
  have hr := AmbientInd.categoricalEquivalences_continuousRestriction D hκ hY
  let r := AmbientInd.continuousRestriction.{u, w} D hκ Y
  -- Restriction `res : Fun^L(X, Y) → Fun⁰(D, Y)` along `D → X`.
  have hGV (x : (V : SSet.{max (u + 1) w}) _⦋0⦌) :
      PresheafAmbient.PreservesSmallColimits.{u} ((functionSpaceVertexEquiv Xh Y).symm x.val) :=
    (mem_smallColimitFunctors_obj_zero _ _ _).1 x.property
  let res : (V : SSet.{max (u + 1) w}) ⟶ (K0 : SSet.{max (u + 1) w}) :=
    Subcomplex.lift (V.ι ≫ (MonoidalClosed.pre Φh).app Y) (by
      apply range_le_fullSubcategory_of_vertices
      intro x
      change PreservesKappaSmallColimits ((functionSpaceVertexEquiv sD Y).symm
        (((MonoidalClosed.pre Φh).app Y).app (op ⦋0⦌) x.val)) κ
      obtain ⟨G, hG⟩ : ∃ G, x.val = functionSpaceVertexEquiv Xh Y G :=
        ⟨_, (Equiv.apply_symm_apply _ _).symm⟩
      have hGs : PresheafAmbient.PreservesSmallColimits.{u} G := by
        have h : PresheafAmbient.PreservesSmallColimits.{u}
            ((functionSpaceVertexEquiv Xh Y).symm x.val) := hGV x
        rwa [hG, Equiv.symm_apply_apply] at h
      rw [hG, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      rw [preservesKappaSmallColimits_iff_isColimitDiagram]
      intro K hK c hc
      have := small_max_of_isKappaSmall.{u, max (u + 1) w, u} hK
      exact (congrArg (fun z ↦ IsColimitDiagram z) (Category.assoc _ _ _)).mp
        (hGs _ ((preservesKappaSmallColimits_iff_isColimitDiagram _ κ).1 hΦh hK c hc)))
  have hres_ι : res ≫ K0.ι = V.ι ≫ (MonoidalClosed.pre Φh).app Y := Subcomplex.lift_ι _ _
  -- `res` is fully faithful: under `Ind_κ(D) ≃ X` it is restriction along the Yoneda embedding.
  let cont := AmbientInd.continuousFunctors.{u, w} D κ Y
  let k : (V : SSet.{max (u + 1) w}) ⟶ (cont : SSet.{max (u + 1) w}) :=
    Subcomplex.lift (V.ι ≫ (MonoidalClosed.pre FIh).app Y) (by
      apply range_le_fullSubcategory_of_vertices
      intro x
      change AmbientInd.PreservesKappaFilteredColimits κ ((functionSpaceVertexEquiv I Y).symm
        (((MonoidalClosed.pre FIh).app Y).app (op ⦋0⦌) x.val))
      obtain ⟨G, hG⟩ : ∃ G, x.val = functionSpaceVertexEquiv Xh Y G :=
        ⟨_, (Equiv.apply_symm_apply _ _).symm⟩
      have hGs : PresheafAmbient.PreservesSmallColimits.{u} G := by
        have h : PresheafAmbient.PreservesSmallColimits.{u}
            ((functionSpaceVertexEquiv Xh Y).symm x.val) := hGV x
        rwa [hG, Equiv.symm_apply_apply] at h
      rw [hG, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      intro K _ hK c hc
      exact (congrArg (fun z ↦ IsColimitDiagram z) (Category.assoc _ _ _)).mp
        (hGs _ ((isColimitDiagram_comp_iff_of_categoricalEquivalences hFIh c).2 hc)))
  have hk_ι : k ≫ cont.ι = V.ι ≫ (MonoidalClosed.pre FIh).app Y := Subcomplex.lift_ι _ _
  have hk : SimplicialMap.IsFullyFaithful k := isFullyFaithful_of_comp_fullSubcategory (by
    refine (congrArg (fun f ↦ SimplicialMap.IsFullyFaithful f) hk_ι).mpr ?_
    exact hVι.comp (isFullyFaithful_of_categoricalEquivalences
      ((categoricalEquivalences_iff_pre FIh).1 hFIh Y)))
  have hres : SimplicialMap.IsFullyFaithful res := by
    refine isFullyFaithful_of_comp_fullSubcategory ?_
    refine (congrArg (fun f ↦ SimplicialMap.IsFullyFaithful f) hres_ι).mpr ?_
    refine isFullyFaithful_of_areHomotopic
      ((areHomotopic_pre_app hyF Y).comp_left V.ι) ?_
    have he : V.ι ≫ (MonoidalClosed.pre (yh ≫ FIh)).app Y = k ≫ r := by
      rw [MonoidalClosed.pre_map, NatTrans.comp_app, ← Category.assoc, ← hk_ι, Category.assoc]
      rfl
    refine (congrArg (fun f ↦ SimplicialMap.IsFullyFaithful f) he).mpr ?_
    exact hk.comp (isFullyFaithful_of_categoricalEquivalences hr)
  -- `res` is essentially surjective, by HTT Propositions 5.3.5.10 and 5.5.1.9.
  have hXhf : HigherToposTheory.HasSmallKappaFilteredColimits.{max (u + 1) w, u, u} Xh κ :=
    ⟨inferInstance, hκ, fun _ p ↦ hXh p⟩
  have hgc (a : sD _⦋0⦌) :
      IsKappaCompactObject.{max (u + 1) w, u, u} κ (Φh.app (op ⦋0⦌) a) := by
    have h₀ := isKappaCompactObject_smallModelInclusion cone hκ hshape a.down
    exact AmbientInd.isKappaCompactObject_uliftFunctor.{u, w} hXhf h₀
  have hΦhff : SimplicialMap.IsFullyFaithful Φh :=
    (isFullyFaithful_ulift_iff _).2 (isFullyFaithful_smallModelInclusion cone hκ hshape)
  have hgen (x : Xh _⦋0⦌) : ∃ (K : SSet.{max (u + 1) w}) (_ : FunctorToTypes.Small.{u} K)
      (_ : IsKappaFiltered K κ) (d : K ⟶ sD) (c : simplicialRightCone K ⟶ Xh),
      AreHomotopic (simplicialRightConeDiagram.app K ≫ c) (d ≫ Φh) ∧ IsColimitDiagram c ∧
        Nonempty (HomotopyCategory.mk (colimitConeApex c) ≅ HomotopyCategory.mk x) := by
    obtain ⟨N, hN, c, hfilt, hc, ⟨i⟩, hv⟩ := exists_closure_presentation cone hκ x.down
    let c' := liftCone.{u + 1, w} c
    have hbase (n : (lift.{u + 1, w}.obj N) _⦋0⦌) : (mapHomotopyCategory Φh).essImage
        (HomotopyCategory.mk ((simplicialRightConeDiagram.app _ ≫ c').app (op ⦋0⦌) n)) := by
      obtain ⟨y, ⟨j⟩⟩ := exists_iso_smallModelInclusion cone hκ hshape (hv n.down)
      refine (essImage_vertex Φh _).2 ⟨ULift.up y, ?_⟩
      have hval : (simplicialRightConeDiagram.app _ ≫ c').app (op ⦋0⦌) n =
          ULift.up ((simplicialRightConeDiagram.app N ≫ c).app (op ⦋0⦌) n.down) := by
        rw [IndAmbient.liftCone_diagram]
        rfl
      rw [hval]
      exact (homotopyCategory_ulift_iso_iff _ _).2 ⟨j⟩
    obtain ⟨d, hd⟩ := exists_areHomotopic_comp_of_mem_essImage hΦhff _ hbase
    refine ⟨lift.{u + 1, w}.obj N, IndAmbient.small_lift N,
      (isKappaFiltered_iff_shared _ κ).2
        ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff N κ).2
          ((isKappaFiltered_iff_shared N κ).1 hfilt)),
      d, c', hd.symm, (isColimitDiagram_liftCone_iff c).2 hc, ?_⟩
    rw [colimitConeApex_liftCone]
    exact (homotopyCategory_ulift_iso_iff _ _).2 ⟨i⟩
  have hsDκ : IsKappaClosed sD κ :=
    isKappaClosed_lift (isKappaClosed_lift (isKappaClosed_smallModel cone hκ hshape)
      (fun _ hK ↦ small_max_of_isKappaSmall.{u, u + 1, u} hK)) (fun _ hK ↦ hsmall hK)
  have hres_es : (mapHomotopyCategory res).EssSurj := ⟨fun z ↦ by
    obtain ⟨g, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    let g' := (functionSpaceVertexEquiv sD Y).symm g.val
    have hg' : PreservesKappaSmallColimits g' κ :=
      (mem_kappaColimitFunctors_obj_zero _ _ κ _).1 g.property
    have hES : (mapHomotopyCategory r).EssSurj :=
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences r
        hr).isEquivalence_mapHomotopyCategory.essSurj
    obtain ⟨y, ⟨e⟩⟩ := hES.mem_essImage (HomotopyCategory.mk g.val)
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    let f' := (functionSpaceVertexEquiv I Y).symm y.val
    have hf' : AmbientInd.PreservesKappaFilteredColimits κ f' :=
      (AmbientInd.mem_continuousFunctors_obj_zero D κ Y y.val).1 y.property
    have hyf : AreHomotopic (yh ≫ f') g' := by
      have hyv : y.val = functionSpaceVertexEquiv I Y f' := (Equiv.apply_symm_apply _ _).symm
      have h₁ : r.app (op ⦋0⦌) y = functionSpaceVertexEquiv sD Y (yh ≫ f') := by
        change ((MonoidalClosed.pre yh).app Y).app (op ⦋0⦌) y.val = _
        rw [hyv, functionSpaceVertexEquiv_pre]
      have h₂ : g.val = functionSpaceVertexEquiv sD Y g' := (Equiv.apply_symm_apply _ _).symm
      refine (areHomotopic_iff_nonempty_iso _ _).2 ⟨?_⟩
      exact eqToIso (congrArg HomotopyCategory.mk h₁.symm) ≪≫ e ≪≫
        eqToIso (congrArg HomotopyCategory.mk h₂)
    let G := Ψ ≫ f'
    have hGs : PresheafAmbient.PreservesSmallColimits.{u} G := by
      refine preservesSmallColimits_of_generators (A := D) hXh hκ Φh hΦhff hgc hgen ?_ ?_
      · intro J _ hJ c hc
        exact (congrArg (fun z ↦ IsColimitDiagram z) (Category.assoc _ _ _)).mp
          (hf' hJ _ ((isColimitDiagram_comp_iff_of_categoricalEquivalences hΨe c).2 hc))
      · intro K hK p
        obtain ⟨x, hx⟩ := hsDκ.exists_colimit hK p
        let c : simplicialRightCone K ⟶ sD := (simplicialUndercategoryVertexEquiv p x).val
        have hc : IsColimitDiagram c := (isInfinityColimit_iff_isColimitDiagram _ _).1 hx
        refine ⟨c, (simplicialUndercategoryVertexEquiv p x).property,
          (preservesKappaSmallColimits_iff_isColimitDiagram _ κ).1 hΦh hK c hc, ?_⟩
        have hh : AreHomotopic (c ≫ Φh ≫ G) (c ≫ g') := by
          have h := ((hΦΨ.comp_right f').trans hyf).comp_left c
          simpa only [Category.assoc] using h
        exact (isColimitDiagram_iff_of_areHomotopic hh).2
          ((preservesKappaSmallColimits_iff_isColimitDiagram _ κ).1 hg' hK c hc)
    let z : (V : SSet.{max (u + 1) w}) _⦋0⦌ :=
      ⟨functionSpaceVertexEquiv Xh Y G, (mem_smallColimitFunctors_obj_zero _ _ _).2 (by
        rw [Equiv.symm_apply_apply]
        exact hGs)⟩
    have h₁ : K0.ι.app (op ⦋0⦌) (res.app (op ⦋0⦌) z) = functionSpaceVertexEquiv sD Y (Φh ≫ G) := by
      change ((MonoidalClosed.pre Φh).app Y).app (op ⦋0⦌) (functionSpaceVertexEquiv Xh Y G) = _
      rw [functionSpaceVertexEquiv_pre]
    have h₂ : K0.ι.app (op ⦋0⦌) g = functionSpaceVertexEquiv sD Y g' :=
      (Equiv.apply_symm_apply _ _).symm
    obtain ⟨φ⟩ := (areHomotopic_iff_nonempty_iso _ _).1
      (show AreHomotopic (Φh ≫ G) g' by simpa only [Category.assoc] using (hΦΨ.comp_right f').trans hyf)
    obtain ⟨ψ⟩ := nonempty_iso_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι _)
      (eqToIso (congrArg HomotopyCategory.mk h₁) ≪≫ φ ≪≫ eqToIso (congrArg HomotopyCategory.mk h₂.symm))
    exact ⟨HomotopyCategory.mk z, ⟨ψ⟩⟩⟩
  -- So `res` is an equivalence.
  have hresE : SSet.categoricalEquivalences res := categoricalEquivalences_of_isFullyFaithful hres hres_es
  obtain ⟨σ, hσ₁, hσ₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse res).1 hresE
  have hσ : AreHomotopic (σ ≫ res) (𝟙 _) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hσ₂
  have hσff : SimplicialMap.IsFullyFaithful σ := isFullyFaithful_of_categoricalEquivalences
    ((SSet.categoricalEquivalences_iff_exists_inverse σ).2 ⟨res, hσ₂, hσ₁⟩)
  -- `θ ∘ res` is restriction along `L ∘ j : C → X`, which is fully faithful on `Fun^L(X, Y)` by
  -- HTT Proposition 5.5.4.20 and HTT Theorem 5.1.5.6.
  let Lh : PresheafAmbient.presheaves.{u, w} C ⟶ Xh := U.map (localization cone)
  let jh := PresheafAmbient.yoneda.{u, w} C
  have hFL : AreHomotopic (sF ≫ Φh) (jh ≫ Lh) := by
    have hre : AreHomotopic (smallModelRetraction cone hκ hshape ≫ smallModelEquiv cone hκ hshape)
        (𝟙 _) := (exists_inverse_categoricalEquivalences
          (categoricalEquivalences_smallModelEquiv cone hκ hshape)).choose_spec.2.2
    have h₁ : AreHomotopic (lift.{u, u + 1}.map (completionFunctor cone hκ hshape) ≫ Φ)
        (printedYonedaEmbedding C ≫ localization cone) := by
      have h := (hre.comp_left (toClosure κ cone)).comp_right (closureSubcategory κ cone).ι
      rw [lift_map_completionFunctor]
      simpa only [Category.assoc, Category.comp_id, toClosure_ι, Φ, smallModelInclusion] using h
    have h := areHomotopic_uliftFunctor_map.{u + 1, w} h₁
    rw [Functor.map_comp] at h
    exact (congrArg (fun z ↦ AreHomotopic (sF ≫ Φh) z) (Functor.map_comp U _ _)).mp h
  have hθ : SimplicialMap.IsFullyFaithful (res ≫ colimitRestriction sF Y κ) := by
    have he : res ≫ colimitRestriction sF Y κ = V.ι ≫ (MonoidalClosed.pre (sF ≫ Φh)).app Y := by
      rw [colimitRestriction, ← Category.assoc, hres_ι, Category.assoc, MonoidalClosed.pre_map,
        NatTrans.comp_app]
    refine (congrArg (fun f ↦ SimplicialMap.IsFullyFaithful f) he).mpr ?_
    refine isFullyFaithful_of_areHomotopic ((areHomotopic_pre_app hFL.symm Y).comp_left V.ι) ?_
    let P := PresheafAmbient.colimitPreservingFunctors.{u, w} C Y
    let m : (V : SSet.{max (u + 1) w}) ⟶ (P : SSet.{max (u + 1) w}) :=
      Subcomplex.lift (V.ι ≫ (MonoidalClosed.pre Lh).app Y) (by
        apply range_le_fullSubcategory_of_vertices
        intro x
        change PresheafAmbient.PreservesSmallColimits.{u} ((functionSpaceVertexEquiv _ Y).symm
          (((MonoidalClosed.pre Lh).app Y).app (op ⦋0⦌) x.val))
        obtain ⟨G, hG⟩ : ∃ G, x.val = functionSpaceVertexEquiv Xh Y G :=
          ⟨_, (Equiv.apply_symm_apply _ _).symm⟩
        have hGs : PresheafAmbient.PreservesSmallColimits.{u} G := by
          have h : PresheafAmbient.PreservesSmallColimits.{u}
              ((functionSpaceVertexEquiv Xh Y).symm x.val) := hGV x
          rwa [hG, Equiv.symm_apply_apply] at h
        rw [hG, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
        intro K _ q hq
        exact (congrArg (fun z ↦ IsColimitDiagram z) (Category.assoc _ _ _)).mp
          (hGs _ ((localization_isLeftAdjoint cone).ulift.isColimitDiagram_comp q hq)))
    have hm_ι : m ≫ P.ι = V.ι ≫ (MonoidalClosed.pre Lh).app Y := Subcomplex.lift_ι _ _
    have hLoc : IsLocalizationFunctor (localization cone) :=
      isLocalizationFunctor_of_leftAdjoint_fullSubcategory _ (localization_isLeftAdjoint cone)
    have hm : SimplicialMap.IsFullyFaithful m := isFullyFaithful_of_comp_fullSubcategory (by
      refine (congrArg (fun f ↦ SimplicialMap.IsFullyFaithful f) hm_ι).mpr ?_
      exact hVι.comp (hLoc.ulift.precomposition_isFullyFaithful Y))
    have hpre : (MonoidalClosed.pre (jh ≫ Lh)).app Y =
        (MonoidalClosed.pre Lh).app Y ≫ (MonoidalClosed.pre jh).app Y := by
      rw [MonoidalClosed.pre_map, NatTrans.comp_app]
    have he' : V.ι ≫ (MonoidalClosed.pre (jh ≫ Lh)).app Y =
        m ≫ (P.ι ≫ (MonoidalClosed.pre jh).app Y) := by
      rw [hpre, ← Category.assoc, ← hm_ι, Category.assoc]
    refine (congrArg (fun f ↦ SimplicialMap.IsFullyFaithful f) he').mpr ?_
    have hyr : SimplicialMap.IsFullyFaithful (PresheafAmbient.yonedaRestriction.{u, w} C Y) :=
      isFullyFaithful_of_categoricalEquivalences
        (PresheafAmbient.categoricalEquivalences_yonedaRestriction C hY)
    exact hm.comp hyr
  have hh : AreHomotopic (σ ≫ res ≫ colimitRestriction sF Y κ) (colimitRestriction sF Y κ) := by
    have h := hσ.comp_right (colimitRestriction sF Y κ)
    simpa only [Category.assoc, Category.id_comp] using h
  exact isFullyFaithful_of_areHomotopic hh (hσff.comp hθ)

end Cocomplete

/-! ### Arbitrary targets -/

section Descent

variable {E : SSet.{max u w}}

include hκ hshape in
/-- **HTT Lemma 6.3.4.2 (3)**, full faithfulness: for `E` with `κ`-small colimits, composition
with the completion `F : C → D` is a fully faithful functor `θ : Fun⁰(D, E) → Fun(C, E)`. -/
theorem isFullyFaithful_colimitRestriction (hE : IsKappaClosed E κ) :
    let _ : E.Quasicategory := hE.quasicategory
    SimplicialMap.IsFullyFaithful
      (colimitRestriction (lift.{u, w}.map (completionFunctor cone hκ hshape)) E κ) := by
  let _ : E.Quasicategory := hE.quasicategory
  -- The enlargement `i : E → E'` of HTT Lemma 5.3.5.7.
  obtain ⟨E', i, hE'q, hi, hE', hiE⟩ := exists_colimitCompleteEnlargement E
  let _ : E'.Quasicategory := hE'q
  let L' := SSet.uliftFunctor.{max u w + 1, max u w}
  let _ : (L'.obj E).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hY : PresheafAmbient.AdmitsSmallColimits.{u} E' := fun {K} hK d ↦
    @hE' K (fun n ↦ small_lift (K.obj n)) d
  have hsmall {K : SSet.{max u w + 1}} (hK : IsKappaSmall K κ) :
      FunctorToTypes.Small.{max u w} K := small_max_of_isKappaSmall hK
  have hiκ : PreservesKappaSmallColimits i κ :=
    preservesKappaSmallColimits_of_liftCone i (fun _ hK ↦ hsmall hK)
      (fun _ _ q hq ↦ (hiE q).2 hq)
  let F := completionFunctor cone hκ hshape
  let D := smallModel cone hκ hshape
  let U' := SSet.uliftFunctor.{max u w + 1, u + 1}
  let sF := U'.map (lift.{u, u + 1}.map F)
  have hcore : SimplicialMap.IsFullyFaithful (colimitRestriction sF E' κ) :=
    isFullyFaithful_colimitRestriction_of_admitsSmallColimits.{u, max u w + 1} cone hκ hshape hY
  -- Comparison of functor categories along `i` and the universe lift.
  let b (A : SSet.{u}) : L'.obj ((ihom (lift.{u, w}.obj A)).obj E) ⟶
      (ihom (U'.obj (lift.{u, u + 1}.obj A))).obj E' :=
    simplicialULiftExpComparison.{max u w, max u w + 1} _ E ≫ (ihom _).map i ≫
      (MonoidalClosed.pre (uliftIso.{u, w} A).inv).app E'
  have hb (A : SSet.{u}) : SimplicialMap.IsFullyFaithful (b A) := by
    have := isIso_simplicialULiftExpComparison.{max u w, max u w + 1} (lift.{u, w}.obj A) E
    have := isIso_pre_app_inv (uliftIso.{u, w} A) E'
    exact (isFullyFaithful_of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso _)).comp
      ((isFullyFaithful_ihom_map hi).comp
        (isFullyFaithful_of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso _)))
  have hb_vertex (A : SSet.{u}) (g : lift.{u, w}.obj A ⟶ E) :
      (b A).app (op ⦋0⦌) (ULift.up (functionSpaceVertexEquiv _ E g)) =
        functionSpaceVertexEquiv _ E' ((uliftIso.{u, w} A).inv ≫ L'.map g ≫ i) := by
    change ((MonoidalClosed.pre (uliftIso.{u, w} A).inv).app E').app (op ⦋0⦌)
      (((ihom _).map i).app (op ⦋0⦌) ((simplicialULiftExpComparison.{max u w, max u w + 1} _ E).app
        (op ⦋0⦌) (ULift.up (functionSpaceVertexEquiv _ E g)))) = _
    rw [simplicialULiftExpComparison_vertex, functionSpaceVertexEquiv_post,
      functionSpaceVertexEquiv_pre]
  let K0 := kappaColimitFunctors (lift.{u, w}.obj D) E κ
  let K0' := kappaColimitFunctors (U'.obj (lift.{u, u + 1}.obj D)) E' κ
  let _ : (lift.{u, w}.obj D).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let _ : (lift.{u, u + 1}.obj D).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let _ : (L'.obj (lift.{u, w}.obj D)).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let _ : (U'.obj (lift.{u, u + 1}.obj D)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let _ : ((ihom (lift.{u, w}.obj D)).obj E).Quasicategory := functorSimplicialSet_quasicategory _ _
  let _ : ((ihom (lift.{u, w}.obj C)).obj E).Quasicategory := functorSimplicialSet_quasicategory _ _
  let _ : ((ihom (U'.obj (lift.{u, u + 1}.obj D))).obj E').Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let _ : (K0 : SSet.{max u w}).Quasicategory := fullSubcategory_quasicategory _
  let a : L'.obj (K0 : SSet.{max u w}) ⟶ (K0' : SSet.{max u w + 1}) :=
    Subcomplex.lift (L'.map K0.ι ≫ b D) (by
      apply range_le_fullSubcategory_of_vertices
      intro x
      change PreservesKappaSmallColimits ((functionSpaceVertexEquiv _ E').symm
        ((b D).app (op ⦋0⦌) (ULift.up x.down.val))) κ
      obtain ⟨g, hg⟩ : ∃ g, x.down.val = functionSpaceVertexEquiv _ E g :=
        ⟨_, (Equiv.apply_symm_apply _ _).symm⟩
      have hgκ : PreservesKappaSmallColimits g κ := by
        have h := (mem_kappaColimitFunctors_obj_zero _ _ κ _).1 x.down.property
        rwa [hg, Equiv.symm_apply_apply] at h
      rw [hg, hb_vertex, Equiv.symm_apply_apply]
      exact preservesKappaSmallColimits_comp
        (preservesKappaSmallColimits_of_categoricalEquivalences
          (SSet.categoricalEquivalences.of_isIso _))
        (preservesKappaSmallColimits_comp
          (preservesKappaSmallColimits_lift_map hgκ (fun _ hK ↦ hsmall hK)) hiκ))
  have ha_ι : a ≫ K0'.ι = L'.map K0.ι ≫ b D := Subcomplex.lift_ι _ _
  have ha : SimplicialMap.IsFullyFaithful a := isFullyFaithful_of_comp_fullSubcategory (by
    refine (congrArg (fun f ↦ SimplicialMap.IsFullyFaithful f) ha_ι).mpr ?_
    exact ((isFullyFaithful_ulift_iff _).2 (isFullyFaithful_fullSubcategory_ι _)).comp (hb D))
  -- The comparison square commutes.
  have hnat : (uliftIso.{u, w} C).inv ≫ L'.map (lift.{u, w}.map F) =
      sF ≫ (uliftIso.{u, w} D).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← uliftIso_hom_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hsq : L'.map (colimitRestriction (lift.{u, w}.map F) E κ) ≫ b C =
      a ≫ colimitRestriction sF E' κ := by
    have hp := simplicialULiftExpComparison_pre.{max u w, max u w + 1} (lift.{u, w}.map F) E
    have hn := (MonoidalClosed.pre (L'.map (lift.{u, w}.map F))).naturality i
    have hpre : (MonoidalClosed.pre (L'.map (lift.{u, w}.map F))).app E' ≫
        (MonoidalClosed.pre (uliftIso.{u, w} C).inv).app E' =
          (MonoidalClosed.pre (uliftIso.{u, w} D).inv).app E' ≫
            (MonoidalClosed.pre sF).app E' := by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
        ← MonoidalClosed.pre_map, hnat]
    simp only [colimitRestriction, Functor.map_comp, Category.assoc, b]
    rw [reassoc_of% ha_ι, reassoc_of% hp]
    simp only [b, Category.assoc]
    rw [← reassoc_of% hn, hpre]
  have h₁ : SimplicialMap.IsFullyFaithful
      (L'.map (colimitRestriction (lift.{u, w}.map F) E κ) ≫ b C) :=
    (congrArg (fun f ↦ SimplicialMap.IsFullyFaithful f) hsq).mpr (ha.comp hcore)
  exact (isFullyFaithful_ulift_iff _).1 (isFullyFaithful_of_comp h₁ (hb C))

end Descent

/-! ### HTT Lemma 6.3.4.2 -/

include hκ hshape in
/-- **HTT Lemma 6.3.4.2** for the completion `F : C → D` of `ColimitCompletion.Construction`:
(1) `D` is small and admits `κ`-small colimits; (2) each `F ∘ f̄_a` is a colimit diagram; (3) for
every `E` with `κ`-small colimits, `θ : Fun⁰(D, E) → Fun(C, E)` is fully faithful, with essential
image the functors carrying each `f̄_a` to a colimit diagram. -/
theorem colimitCompletion_completionFunctor :
    IsKappaClosed (smallModel cone hκ hshape) κ ∧
      (∀ a, IsColimitDiagram (cone a ≫ completionFunctor cone hκ hshape)) ∧
      ∀ (E : SSet.{max u w}) (hE : IsKappaClosed E κ),
        let _ : E.Quasicategory := hE.quasicategory
        SimplicialMap.IsFullyFaithful
            (colimitRestriction (lift.{u, w}.map (completionFunctor cone hκ hshape)) E κ) ∧
          ∀ f : lift.{u, w}.obj C ⟶ E,
            (mapHomotopyCategory (colimitRestriction
                (lift.{u, w}.map (completionFunctor cone hκ hshape)) E κ)).essImage
              (HomotopyCategory.mk (functionSpaceVertexEquiv (lift.{u, w}.obj C) E f)) ↔
              ∀ a, IsColimitDiagram (liftCone.{u, w} (cone a) ≫ f) :=
  ⟨isKappaClosed_smallModel cone hκ hshape, isColimitDiagram_completionFunctor cone hκ hshape,
    fun _ hE ↦ ⟨isFullyFaithful_colimitRestriction cone hκ hshape hE,
      mem_essImage_colimitRestriction_completionFunctor_iff cone hκ hshape hE⟩⟩

end

/-- **HTT Lemma 6.3.4.2.** -/
theorem smallColimitCompletionStatement : SmallColimitCompletionStatement.{u, w} :=
  smallColimitCompletionStatement_of_isFullyFaithful fun _ _ _ hκ _ _ hshape cone _ hE ↦
    isFullyFaithful_colimitRestriction cone hκ hshape hE

end HigherToposTheory.ColimitCompletion
