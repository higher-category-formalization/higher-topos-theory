module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellPasting
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.MateInvariance
import HigherToposTheory.Chapter7.ToposSquareCoherence

/-!
HTT 6.3.5.13 (b″), p. 625. The terminal shift and mate orientation follow
Keima Akasaka (Hub #4060, comment 8021263839).
-/

open CategoryTheory
namespace HigherToposTheory.ShiftSection
open ProperGeometricMorphisms ToposSquareCoherence

/-- Transfer the classified mate to the transport square. The equality is
the output of CellPaste, with the original cell on each side. -/
private theorem isLeftAdjointable_of_corners
    {U V W Z X Y M N : Type*}
    [Category* U] [Category* V] [Category* W] [Category* Z]
    [Category* X] [Category* Y] [Category* M] [Category* N]
    {I : U ⥤ W} {G : U ⥤ V} {J : V ⥤ Z} {L : W ⥤ Z}
    {i : X ⥤ M} {g : X ⥤ Y} {r : Y ⥤ N} {k : M ⥤ N}
    {A : U ⥤ X} {B : V ⥤ Y} {C : W ⥤ M} {D : Z ⥤ N}
    [A.IsEquivalence] [B.IsEquivalence] [C.IsEquivalence] [D.IsEquivalence]
    {JL : Z ⥤ V} {IL : W ⥤ U} (a₀ : JL ⊣ J) (a₁ : IL ⊣ I)
    (ci : I ⋙ C ≅ A ⋙ i) (cg : G ⋙ B ≅ A ⋙ g)
    (cr : J ⋙ D ≅ B ⋙ r) (ck : L ⋙ D ≅ C ⋙ k)
    (θ : i ⋙ k ≅ g ⋙ r) (η : I ⋙ L ≅ G ⋙ J)
    (hw : (Functor.whiskerLeft I ck.hom ≫ Functor.whiskerRight ci.hom k) ≫
        Functor.whiskerLeft A θ.hom =
      Functor.whiskerRight η.hom D ≫ Functor.whiskerLeft G cr.hom ≫ Functor.whiskerRight cg.hom r)
    (hθ : IsLeftAdjointable θ) : IsLeftAdjointable η := by
  have h := isLeftAdjointable_paste_vertical cg.symm θ
    (isLeftAdjointable_of_isEquivalence cg.symm) hθ
  apply isLeftAdjointable_of_paste_vertical_of_isEquivalence_right a₀ a₁ η ck.symm
  refine (isLeftAdjointable_iff_of_natIso (Iso.refl G) ci (Iso.refl k) cr _ _ ?_).2 h
  ext x
  have hx := NatTrans.congr_app hw x
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Iso.refl_hom, NatTrans.id_app, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.comp_obj, Functor.comp_map, Category.id_comp, Category.comp_id,
    Category.assoc] at hx ⊢
  apply (cancel_epi (ck.hom.app (I.obj x))).1
  simpa [← Functor.map_comp] using congrArg (· ≫ r.map (cg.inv.app x)) hx

open SSet LeanFormalizations.Quasicategories IntervalCorrespondence
open scoped Simplicial
universe u v

/-- Apply the transfer to the transposed correspondence mate. The two face
equations remain explicit, including their shared diagonal at each vertex. -/
private theorem transportSquare_of_cellFaces
    {M' M : SSet.{v}} (P : M' ⟶ M) (f : M ⟶ Δ[1])
    (hf : IsCartesianFibration f) (hf' : IsCartesianFibration (P ≫ f))
    {R : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    {K : correspondenceFiber (P ≫ f) 1 ⟶ correspondenceFiber (P ≫ f) 0}
    (hr : (strictIntervalCorrespondence f).IsAssociatedRight R)
    (hk : (strictIntervalCorrespondence (P ≫ f)).IsAssociatedRight K)
    {B₀ : VerticalRight P f 0} {B₁ : VerticalRight P f 1}
    (a₀ : mapHomotopyCategory (correspondenceFiberMap P f 0) ⊣ mapHomotopyCategory B₀)
    (a₁ : mapHomotopyCategory (correspondenceFiberMap P f 1) ⊣ mapHomotopyCategory B₁)
    {X Y T N : SSet.{u}}
    {i : HomotopyCategory X ⥤ HomotopyCategory T}
    {g : HomotopyCategory X ⥤ HomotopyCategory Y}
    {r : HomotopyCategory Y ⥤ HomotopyCategory N}
    {k : HomotopyCategory T ⥤ HomotopyCategory N}
    {d : HomotopyCategory X ⥤ HomotopyCategory N}
    (lower : i ⋙ k ≅ d) (upper : g ⋙ r ≅ d)
    (hθ : IsLeftAdjointable (lower ≪≫ upper.symm))
    {A : HomotopyCategory (correspondenceFiber f 1) ⥤ HomotopyCategory X}
    {B : HomotopyCategory (correspondenceFiber f 0) ⥤ HomotopyCategory Y}
    {C : HomotopyCategory (correspondenceFiber (P ≫ f) 1) ⥤ HomotopyCategory T}
    {D : HomotopyCategory (correspondenceFiber (P ≫ f) 0) ⥤ HomotopyCategory N}
    [A.IsEquivalence] [B.IsEquivalence] [C.IsEquivalence] [D.IsEquivalence]
    (ci : mapHomotopyCategory B₁ ⋙ C ≅ A ⋙ i)
    (cg : mapHomotopyCategory R ⋙ B ≅ A ⋙ g)
    (cr : mapHomotopyCategory B₀ ⋙ D ≅ B ⋙ r)
    (ck : mapHomotopyCategory K ⋙ D ≅ C ⋙ k) :
    let w := transportCell P f hf hf' hr hk a₀ a₁
    let I := mapHomotopyCategory B₁
    let G := mapHomotopyCategory R
    let L := mapHomotopyCategory K
    (∀ x : (correspondenceFiber f 1) _⦋0⦌,
      let y := HomotopyCategory.mk x
      ∃ diagonal : D.obj (L.obj (I.obj y)) ⟶ d.obj (A.obj y),
        ck.hom.app (I.obj y) ≫ k.map (ci.hom.app y) = diagonal ≫ lower.inv.app (A.obj y) ∧
        (D.map (w.app y) ≫ cr.hom.app (G.obj y)) ≫ r.map (cg.hom.app y) =
          diagonal ≫ upper.inv.app (A.obj y)) →
    ∃ _hw : IsIso w, IsLeftAdjointableSquare (p' := R) (p := K)
      (q' := B₁) (q := B₀) (asIso w) := by
  intro w I G L faces
  have hp := cellPaste_of_faces lower upper w A B C D ci cg cr ck faces
  have hw : IsIso w := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro x
    have hx := NatTrans.congr_app hp x
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at hx
    have hmap : IsIso (D.map (w.app x) ≫ cr.hom.app (G.obj x) ≫ r.map (cg.hom.app x)) := by
      rw [← hx]
      infer_instance
    have : IsIso (D.map (w.app x)) :=
      IsIso.of_isIso_comp_right _ (cr.hom.app (G.obj x) ≫ r.map (cg.hom.app x))
    exact isIso_of_reflects_iso _ D
  exact ⟨hw, isLeftAdjointable_of_corners a₀ a₁ ci cg cr ck _ (asIso w) hp hθ⟩

end HigherToposTheory.ShiftSection
