module

public import HigherToposTheory.Chapter6.InfinityToposDescent

import HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter2.OppositeColimitDiagrams
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter5.IndAmbientArrows
import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter6.SquareShapeComparison
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
import LeanFormalizations.Quasicategories.FilteredUniverseJoin
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# HTT Proposition 6.1.3.10 in every ambient universe

[HTT Proposition 6.1.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=566)
(printed pp. 548–549): in an ∞-topos `X`,

1. colimits are universal (`IsInfinityTopos.hasSmallUniversalColimits_anyUniverse`);
2. for every pushout square in the arrow ∞-category `Fun(Δ¹, X)` whose two incoming legs
   (`arrowSquareHorizontal 0` and `arrowSquareVertical 0`) are Cartesian transformations, the two
   outgoing legs (`arrowSquareHorizontal 1` and `arrowSquareVertical 1`) are Cartesian
   transformations (`IsInfinityTopos.hasCartesianArrowPushouts`,
   `IsInfinityTopos.isCartesianTransformation_of_pushoutSquare`).

Here `X : SSet.{max (u + 1) v}` is an ∞-topos `IsInfinityTopos.{u, v} X` in an arbitrary ambient
universe. Its presheaf ∞-category `PresheafAmbient.presheaves.{u, v} C` is the lift along
`SSet.uliftFunctor` of `Fun(C^op, spaces)`. We transfer pushout existence, clause (2), and
universal colimits of `u`-small shape along this lift (pushout and pullback squares, Cartesian
edges for target evaluation and colimit cones all correspond), and then descend along the left
exact localization as in `HigherToposTheory.Chapter6.InfinityToposDescent`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
  (arrowEndpoint fullyFaithfulSSetULift uliftStdIso uliftJoinIso uliftJoinStdIso)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 3: Ambient universe lift for `PresheafAmbient.presheaves` -/

private def uliftHornIso (n : ℕ) (i : Fin (n + 1)) :
    (SSet.uliftFunctor.{v, u}).obj (horn n i : SSet.{u}) ≅ (horn n i : SSet.{max u v}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val.down, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨ULift.up x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

private def uliftSquareIso :
    (SSet.uliftFunctor.{v, u}).obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≅
      (Δ[1] : SSet.{max u v}) ⊗ Δ[1] :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ (ULift.up x.down.1.down, ULift.up x.down.2.down)
      invFun := fun x ↦ ULift.up (ULift.up x.1.down, ULift.up x.2.down)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

private def liftBoundaryIso (n : ℕ) :
    (SSet.uliftFunctor.{v, u}).obj (∂Δ[n] : SSet.{u}) ≅ (∂Δ[n] : SSet.{max u v}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val.down, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨ULift.up x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

/-- A vertex is final exactly when its universe lift is final. -/
private theorem isFinal_lift_iff {X : SSet.{u}} (x : X _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsFinal ((SSet.uliftFunctor.{v, u}).obj X) (ULift.up x) ↔
      LeanFormalizations.Quasicategories.IsFinal X x := by
  let L := SSet.uliftFunctor.{v, u}
  let ff := fullyFaithfulSSetULift.{u, v}
  constructor
  · intro h n f hf
    let b := liftBoundaryIso.{u, v} (n + 1)
    let d := uliftStdIso.{u, v} ⦋n + 1⦌
    have hi : b.hom ≫ (boundary (n + 1)).ι = L.map (boundary (n + 1)).ι ≫ d.hom := rfl
    have hv : (b.inv ≫ L.map f).app (op ⦋0⦌)
        (LeanFormalizations.Quasicategories.boundaryLastVertex n) = ULift.up x :=
      congrArg ULift.up hf
    obtain ⟨g, hg⟩ := h n _ hv
    refine ⟨ff.preimage (d.hom ≫ g), ff.map_injective ?_⟩
    rw [Functor.map_comp, ff.map_preimage, ← Category.assoc, ← hi,
      Category.assoc, hg, Iso.hom_inv_id_assoc]
  · intro h n f hf
    let b := liftBoundaryIso.{u, v} (n + 1)
    let d := uliftStdIso.{u, v} ⦋n + 1⦌
    let f' := ff.preimage (b.hom ≫ f)
    have hv := congrArg (fun m : L.obj (∂Δ[n + 1] : SSet.{u}) ⟶ L.obj X ↦
        m.app (op ⦋0⦌) (ULift.up (LeanFormalizations.Quasicategories.boundaryLastVertex.{u} n)))
      (ff.map_preimage (b.hom ≫ f))
    change ULift.up (f'.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n)) =
      f.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n) at hv
    rw [hf] at hv
    obtain ⟨g, hg⟩ := h n f' (ULift.up.inj hv)
    refine ⟨d.inv ≫ L.map g, (cancel_epi b.hom).1 ?_⟩
    have hi : b.hom ≫ (boundary (n + 1)).ι = L.map (boundary (n + 1)).ι ≫ d.hom := rfl
    rw [← Category.assoc, hi, Category.assoc, d.hom_inv_id_assoc, ← Functor.map_comp, hg]
    exact ff.map_preimage _

private theorem isFinal_iff_of_iso {X Y : SSet.{w}} (e : X ≅ Y) (x : X _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsFinal X x ↔
      LeanFormalizations.Quasicategories.IsFinal Y (e.hom.app (op ⦋0⦌) x) := by
  refine ⟨fun h ↦ h.map_iso e, fun h ↦ ?_⟩
  have h' := h.map_iso e.symm
  have hx : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x
  rwa [Iso.symm_hom, hx] at h'

/-- Lift a limit cone, keeping its shape and the standard point at its apex. -/
private def liftLeftCone {K B : SSet.{u}} (c : simplicialLeftCone K ⟶ B) :
    simplicialLeftCone ((SSet.uliftFunctor.{v, u}).obj K) ⟶ (SSet.uliftFunctor.{v, u}).obj B :=
  (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u, v} ⦋0⦌ K).inv ≫
    (SSet.uliftFunctor.{v, u}).map c

private theorem liftLeftCone_diagram {K B : SSet.{u}} (c : simplicialLeftCone K ⟶ B) :
    simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{v, u}).obj K) ≫ liftLeftCone.{u, v} c =
      (SSet.uliftFunctor.{v, u}).map (simplicialLeftConeDiagram.app K ≫ c) := by
  change _ ≫ (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u, v} ⦋0⦌ K).inv ≫
    (SSet.uliftFunctor.{v, u}).map c = (SSet.uliftFunctor.{v, u}).map (_ ≫ c)
  have h : (SSet.uliftFunctor.{v, u}).map (simplicialLeftConeDiagram.app K) ≫
      (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u, v} ⦋0⦌ K).hom =
      simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{v, u}).obj K) :=
    LeanFormalizations.Quasicategories.uliftStdJoinIso_inr ⦋0⦌ K
  rw [← h, Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]

private theorem isLimitDiagram_iff_shared {K B : SSet.{w}} (p : K ⟶ B)
    (c : simplicialLeftCone K ⟶ B) (hc : simplicialLeftConeDiagram.app K ≫ c = p) :
    IsLimitDiagram c ↔ LeanFormalizations.Quasicategories.IsFinal
      (LeanFormalizations.Quasicategories.leftJoinExtensions p) (Under.homMk c hc) := by
  let x := (simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩
  have hx : (simplicialOvercategoryVertexEquiv p x).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hs : (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) x = Under.homMk c hc := by
    apply Under.UnderMorphism.ext
    exact (sharedOvercategoryVertex_right p x).trans hx
  calc
    IsLimitDiagram c ↔ IsInfinityLimit p x := hx ▸
      (isInfinityLimit_iff_isLimitDiagram p x).symm
    _ ↔ _ := by
      rw [isInfinityLimit_iff_isLimitCone]
      change LeanFormalizations.Quasicategories.IsFinal _ _ ↔ _
      rw [hs]

/-- A cone is a limit diagram exactly when its universe lift is. -/
private theorem isLimitDiagram_liftLeftCone_iff {K B : SSet.{u}}
    (c : simplicialLeftCone K ⟶ B) :
    IsLimitDiagram (liftLeftCone.{u, v} c) ↔ IsLimitDiagram c := by
  let p := simplicialLeftConeDiagram.app K ≫ c
  let x : (LeanFormalizations.Quasicategories.leftJoinExtensions p) _⦋0⦌ := Under.homMk c rfl
  let e := LeanFormalizations.Quasicategories.uliftLeftJoinExtensionsIso.{u, v} p
  have he : e.hom.app (op ⦋0⦌) (ULift.up x) =
      (Under.homMk (liftLeftCone.{u, v} c) (liftLeftCone_diagram c) :
        (LeanFormalizations.Quasicategories.leftJoinExtensions
          ((SSet.uliftFunctor.{v, u}).map p)) _⦋0⦌) := by
    apply Under.UnderMorphism.ext
    simp only [e, LeanFormalizations.Quasicategories.uliftLeftJoinExtensionsIso,
      NatIso.ofComponents_hom_app]
    change liftLeftCone.{u, v} c ≫ 𝟙 _ = liftLeftCone.{u, v} c
    exact Category.comp_id _
  rw [isLimitDiagram_iff_shared _ _ (liftLeftCone_diagram c),
    isLimitDiagram_iff_shared p c rfl, ← he, ← isFinal_iff_of_iso]
  exact isFinal_lift_iff x

private theorem ulift_squareIsoNerve_app_zero (p : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :
    ((uliftSquareIso.{u, v}.hom ≫ squareIsoNerve.{max u v}.hom).app (op ⦋0⦌) (ULift.up p)).obj 0 =
      ⟨(squareIsoNerve.{u}.hom.app (op ⦋0⦌) p).obj 0 |>.down⟩ := rfl

private theorem ulift_isPushoutSquare_iff {B : SSet.{u}}
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ B) :
    IsPushoutSquare (uliftSquareIso.{u, v}.inv ≫ (SSet.uliftFunctor.{v, u}).map s) ↔
      IsPushoutSquare s := by
  let F := SSet.uliftFunctor.{v, u}
  let eH := uliftHornIso.{u, v} 2 0
  let eSq := uliftSquareIso.{u, v}
  have hcomm :
      simplicialJoinBifunctor.map (eH.inv ×ₘ 𝟙 (Δ[0] : SSet.{max u v})) ≫
          (uliftJoinStdIso.{u, v} (Λ[2, 0] : SSet.{u}) ⦋0⦌).inv ≫
          F.map horn20RightConeIsoSquare.hom ≫ eSq.hom =
        horn20RightConeIsoSquare.hom := by
    apply (cancel_mono squareIsoNerve.hom).1
    apply nerve_poset_join_hom_ext <;> apply nerve_poset_hom_ext
    · intro x
      have h1 : simplicialJoinInl (Λ[2, 0] : SSet.{max u v}) Δ[0] ≫
          simplicialJoinBifunctor.map (eH.inv ×ₘ 𝟙 Δ[0]) ≫
          (uliftJoinStdIso.{u, v} (Λ[2, 0] : SSet.{u}) ⦋0⦌).inv ≫
          F.map horn20RightConeIsoSquare.hom =
          eH.inv ≫ F.map (simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫
            horn20RightConeIsoSquare.hom) := by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
        have hInl : simplicialJoinInl (F.obj (Λ[2, 0] : SSet.{u})) Δ[0] ≫
            (uliftJoinStdIso.{u, v} (Λ[2, 0] : SSet.{u}) ⦋0⦌).inv =
            F.map (simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0]) := by
          apply (cancel_mono (uliftJoinStdIso.{u, v} (Λ[2, 0] : SSet.{u}) ⦋0⦌).hom).1
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          exact (LeanFormalizations.Quasicategories.uliftJoinStdIso_inl _ ⦋0⦌).symm
        rw [← Category.assoc _ (uliftJoinStdIso _ _).inv, hInl, ← Functor.map_comp]
      have hLHS := congrArg (fun f ↦ (f ≫ eSq.hom ≫ squareIsoNerve.hom).app (op ⦋0⦌) x) h1
      simp only [Category.assoc] at hLHS ⊢
      rw [hLHS]
      obtain ⟨x, hx⟩ := x
      obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      apply ComposableArrows.ext₀
      have hR := congrArg (fun f ↦ (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, hx⟩).obj 0)
        horn20RightConeIsoSquare_hom_inl.{max u v}
      have hL := congrArg (fun f ↦ (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, hx⟩).obj 0)
        horn20RightConeIsoSquare_hom_inl.{u}
      change ((eSq.hom ≫ squareIsoNerve.hom).app (op ⦋0⦌)
        (ULift.up ((simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom).app
          (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, hx⟩))).obj 0 = _
      rw [ulift_squareIsoNerve_app_zero]
      change (⟨((simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom ≫
        squareIsoNerve.hom).app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, hx⟩).obj 0 |>.down⟩ : SquarePoset.{max u v}) = _
      rw [hL, hR]
      fin_cases k <;> rfl
    · intro y
      have h1 : simplicialJoinInr (Λ[2, 0] : SSet.{max u v}) Δ[0] ≫
          simplicialJoinBifunctor.map (eH.inv ×ₘ 𝟙 Δ[0]) ≫
          (uliftJoinStdIso.{u, v} (Λ[2, 0] : SSet.{u}) ⦋0⦌).inv ≫
          F.map horn20RightConeIsoSquare.hom =
          (uliftStdIso.{u, v} ⦋0⦌).inv ≫
            F.map (simplicialJoinInr (Λ[2, 0] : SSet.{u}) Δ[0] ≫
              horn20RightConeIsoSquare.hom) := by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
        exact IndAmbient.liftCone_point horn20RightConeIsoSquare.hom
      have hLHS := congrArg (fun f ↦ (f ≫ eSq.hom ≫ squareIsoNerve.hom).app (op ⦋0⦌) y) h1
      simp only [Category.assoc] at hLHS ⊢
      rw [hLHS]
      apply ComposableArrows.ext₀
      have hR := congrArg (fun f ↦ (f.app (op ⦋0⦌) y).obj 0)
        horn20RightConeIsoSquare_hom_inr.{max u v}
      have hL := congrArg (fun f ↦ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0)
        horn20RightConeIsoSquare_hom_inr.{u}
      have hy : ((uliftStdIso.{u, v} ⦋0⦌).inv.app (op ⦋0⦌) y).down = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      change ((eSq.hom ≫ squareIsoNerve.hom).app (op ⦋0⦌)
        (ULift.up ((simplicialJoinInr (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom).app
          (op ⦋0⦌) ((uliftStdIso.{u, v} ⦋0⦌).inv.app (op ⦋0⦌) y).down))).obj 0 = _
      rw [hy, ulift_squareIsoNerve_app_zero]
      change (⟨((simplicialJoinInr (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom ≫
        squareIsoNerve.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0 |>.down⟩ : SquarePoset.{max u v}) = _
      rw [hL, hR]
      rfl
  rw [IsPushoutSquare, IsPushoutSquare, ← IndAmbient.isColimitDiagram_liftCone_iff.{u, v},
    isColimitDiagram_iff_of_iso eH.symm]
  have heq :
      simplicialJoinBifunctor.map (eH.inv ×ₘ 𝟙 (Δ[0] : SSet.{max u v})) ≫
          IndAmbient.liftCone.{u, v} (horn20RightConeIsoSquare.hom ≫ s) =
        horn20RightConeIsoSquare.hom ≫ eSq.inv ≫ F.map s := by
    dsimp only [IndAmbient.liftCone]
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, ← hcomm]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  exact Iff.of_eq (congrArg IsColimitDiagram heq.symm)

private theorem ulift_isPullbackSquare_iff {B : SSet.{u}}
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ B) :
    IsPullbackSquare (uliftSquareIso.{u, v}.inv ≫ (SSet.uliftFunctor.{v, u}).map s) ↔
      IsPullbackSquare s := by
  let F := SSet.uliftFunctor.{v, u}
  let eH := uliftHornIso.{u, v} 2 2
  let eSq := uliftSquareIso.{u, v}
  have hcomm :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u v}) ×ₘ eH.inv) ≫
          (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u, v} ⦋0⦌ (Λ[2, 2] : SSet.{u})).inv ≫
          F.map horn22LeftConeIsoSquare.hom ≫ eSq.hom =
        horn22LeftConeIsoSquare.hom := by
    apply (cancel_mono squareIsoNerve.hom).1
    apply nerve_poset_join_hom_ext <;> apply nerve_poset_hom_ext
    · intro x
      have h1 : simplicialJoinInl (Δ[0] : SSet.{max u v}) (Λ[2, 2] : SSet.{max u v}) ≫
          simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ eH.inv) ≫
          (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u, v} ⦋0⦌ (Λ[2, 2] : SSet.{u})).inv ≫
          F.map horn22LeftConeIsoSquare.hom =
          (uliftStdIso.{u, v} ⦋0⦌).inv ≫
            F.map (simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
              horn22LeftConeIsoSquare.hom) := by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
        have hInl : (uliftStdIso.{u, v} ⦋0⦌).hom ≫
            simplicialJoinInl (Δ[0] : SSet.{max u v}) (F.obj (Λ[2, 2] : SSet.{u})) ≫
            (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u, v} ⦋0⦌ (Λ[2, 2] : SSet.{u})).inv =
            F.map (simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u})) := by
          apply (cancel_mono (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u, v} ⦋0⦌ (Λ[2, 2] : SSet.{u})).hom).1
          rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          exact (LeanFormalizations.Quasicategories.uliftStdJoinIso_inl ⦋0⦌ _).symm
        apply (cancel_epi (uliftStdIso.{u, v} ⦋0⦌).hom).1
        simp only [Functor.map_comp]
        rw [← hInl]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rfl
      have hLHS := congrArg (fun f ↦ (f ≫ eSq.hom ≫ squareIsoNerve.hom).app (op ⦋0⦌) x) h1
      simp only [Category.assoc] at hLHS ⊢
      rw [hLHS]
      apply ComposableArrows.ext₀
      have hR := congrArg (fun f ↦ (f.app (op ⦋0⦌) x).obj 0)
        simplicialJoinInl_horn22LeftConeIsoSquare.{max u v}
      have hL := congrArg (fun f ↦ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0)
        simplicialJoinInl_horn22LeftConeIsoSquare.{u}
      have hx : ((uliftStdIso.{u, v} ⦋0⦌).inv.app (op ⦋0⦌) x).down = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      change ((eSq.hom ≫ squareIsoNerve.hom).app (op ⦋0⦌)
        (ULift.up ((simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
          horn22LeftConeIsoSquare.hom).app (op ⦋0⦌)
          ((uliftStdIso.{u, v} ⦋0⦌).inv.app (op ⦋0⦌) x).down))).obj 0 = _
      rw [hx, ulift_squareIsoNerve_app_zero]
      change (⟨((simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
        horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)).obj 0 |>.down⟩ : SquarePoset.{max u v}) = _
      rw [hL, hR]
      rfl
    · intro y
      have h1 : simplicialJoinInr (Δ[0] : SSet.{max u v}) (Λ[2, 2] : SSet.{max u v}) ≫
          simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ eH.inv) ≫
          (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u, v} ⦋0⦌ (Λ[2, 2] : SSet.{u})).inv ≫
          F.map horn22LeftConeIsoSquare.hom =
          eH.inv ≫ F.map (simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
            horn22LeftConeIsoSquare.hom) := by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
        exact congrArg (eH.inv ≫ ·) (liftLeftCone_diagram horn22LeftConeIsoSquare.hom)
      have hLHS := congrArg (fun f ↦ (f ≫ eSq.hom ≫ squareIsoNerve.hom).app (op ⦋0⦌) y) h1
      simp only [Category.assoc] at hLHS ⊢
      rw [hLHS]
      obtain ⟨y, hy⟩ := y
      obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
      apply ComposableArrows.ext₀
      have hR := congrArg (fun f ↦ (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, hy⟩).obj 0)
        simplicialJoinInr_horn22LeftConeIsoSquare.{max u v}
      have hL := congrArg (fun f ↦ (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, hy⟩).obj 0)
        simplicialJoinInr_horn22LeftConeIsoSquare.{u}
      change ((eSq.hom ≫ squareIsoNerve.hom).app (op ⦋0⦌)
        (ULift.up ((simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
          horn22LeftConeIsoSquare.hom).app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, hy⟩))).obj 0 = _
      rw [ulift_squareIsoNerve_app_zero]
      change (⟨((simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
        horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom).app (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm k, hy⟩).obj 0 |>.down⟩ : SquarePoset.{max u v}) = _
      rw [hL, hR]
      fin_cases k <;> rfl
  rw [IsPullbackSquare, IsPullbackSquare, ← isLimitDiagram_liftLeftCone_iff.{u, v},
    isLimitDiagram_iff_of_iso eH.symm]
  have heq :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u v}) ×ₘ eH.inv) ≫
          liftLeftCone.{u, v} (horn22LeftConeIsoSquare.hom ≫ s) =
        horn22LeftConeIsoSquare.hom ≫ eSq.inv ≫ F.map s := by
    dsimp only [liftLeftCone]
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, ← hcomm]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  exact Iff.of_eq (congrArg IsLimitDiagram heq.symm)

private theorem ulift_uncurry_liftArrows {B : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj B) :
    uncurry ((uliftStdIso.{u, v} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v, u}).map e ≫
        IndAmbient.liftArrows.{u, v} B) =
      uliftSquareIso.{u, v}.inv ≫ (SSet.uliftFunctor.{v, u}).map (uncurry e) := by
  dsimp only [IndAmbient.liftArrows]
  rw [uncurry_natural_left, ← Category.assoc ((SSet.uliftFunctor.{v, u}).map e), uncurry_pre_app,
    uncurry_map_simplicialULiftExpComparison, ← Category.assoc, ← Category.assoc]
  congr 1
  let F := SSet.uliftFunctor.{v, u}
  let μ := asIso (Functor.LaxMonoidal.μ F (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}))
  change _ ≫ μ.hom = _
  rw [← Iso.eq_comp_inv]
  have h₀ : μ.inv ≫ fst _ _ = F.map (fst _ _) := by
    rw [← Functor.Monoidal.μ_fst F (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})]
    exact μ.inv_hom_id_assoc _
  have h₁ : μ.inv ≫ snd _ _ = F.map (snd _ _) := by
    rw [← Functor.Monoidal.μ_snd F (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})]
    exact μ.inv_hom_id_assoc _
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, h₀, whiskerRight_fst, ← Category.assoc, whiskerLeft_fst]
    apply SSet.hom_ext; intro d; ext ⟨x, y⟩; rfl
  · rw [Category.assoc, Category.assoc, h₁, whiskerRight_snd, whiskerLeft_snd]
    apply SSet.hom_ext; intro d; ext ⟨x, y⟩; rfl

private theorem ulift_isCartesianEdge_arrowTarget_iff {B : SSet.{u}} [B.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj B) :
    let : ((SSet.uliftFunctor.{v, u}).obj B).Quasicategory :=
      (LeanFormalizations.Quasicategories.quasicategory_ulift_iff B).2 inferInstance
    IsCartesianEdge (arrowEndpoint ((SSet.uliftFunctor.{v, u}).obj B) 1)
      ((uliftStdIso.{u, v} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v, u}).map e ≫
        IndAmbient.liftArrows.{u, v} B) ↔
      IsCartesianEdge (arrowEndpoint B 1) e := by
  let : ((SSet.uliftFunctor.{v, u}).obj B).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff B).2 inferInstance
  rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare,
    isCartesianEdge_arrowTarget_iff_isPullbackSquare,
    ulift_uncurry_liftArrows, ulift_isPullbackSquare_iff]

private theorem ulift_admitsSmallColimits {B : SSet.{u + 1}}
    (hB : PresheafAmbient.AdmitsSmallColimits.{u} B) :
    PresheafAmbient.AdmitsSmallColimits.{u} ((SSet.uliftFunctor.{v, u + 1}).obj B) := by
  intro K hK d
  let : FunctorToTypes.Small.{u + 1} K := fun m ↦ by
    let : Small.{u} (K.obj m) := hK m
    exact Small.mk' ((equivShrink (K.obj m)).trans Equiv.ulift.{u + 1}.symm)
  let J := FunctorToTypes.shrink.{u + 1} K
  let e := IndAmbient.shrinkLiftIso.{u + 1, v} K
  let : FunctorToTypes.Small.{u} J := fun m ↦
    small_of_injective ((e.app m).toEquiv.injective.comp ULift.up_injective)
  let ff := fullyFaithfulSSetULift.{u + 1, v}
  let d₀ := ff.preimage (e.hom ≫ d)
  obtain ⟨q₀, hq₀, hColim₀⟩ := hB d₀
  let q := simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 (Δ[0] : SSet.{max (u + 1) v})) ≫
    IndAmbient.liftCone.{u + 1, v} q₀
  refine ⟨q, ?_, ?_⟩
  · dsimp only [q]
    change simplicialJoinInl K Δ[0] ≫
      simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 Δ[0]) ≫ IndAmbient.liftCone.{u + 1, v} q₀ = d
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
    change e.inv ≫ simplicialRightConeDiagram.app (IndAmbient.lift.{u + 1, v}.obj J) ≫
      IndAmbient.liftCone.{u + 1, v} q₀ = d
    rw [IndAmbient.liftCone_diagram, hq₀, ff.map_preimage, Iso.inv_hom_id_assoc]
  · exact (isColimitDiagram_iff_of_iso e.symm _).1
      ((IndAmbient.isColimitDiagram_liftCone_iff q₀).2 hColim₀)

private theorem ulift_hasSmallUniversalColimits {B : SSet.{u + 1}} [B.Quasicategory]
    (hColimB : PresheafAmbient.AdmitsSmallColimits.{u} B)
    (hUnivB : HasSmallUniversalColimits.{u + 1, u} B) :
    HasSmallUniversalColimits.{max (u + 1) v, u} ((SSet.uliftFunctor.{v, u + 1}).obj B) := by
  let F := SSet.uliftFunctor.{v, u + 1}
  let ff := fullyFaithfulSSetULift.{u + 1, v}
  let : (F.obj B).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff B).2 inferInstance
  let : IsIso (IndAmbient.liftArrows.{u + 1, v} B) := IndAmbient.isIso_liftArrows B
  let eArr := asIso (IndAmbient.liftArrows.{u + 1, v} B)
  have hPB_B : IsCartesianFibration (arrowEndpoint B 1) := by
    exact (hUnivB Δ[0]).1
  have hPB_FB : IsCartesianFibration (arrowEndpoint (F.obj B) 1) := by
    apply isCartesianFibration_arrowTarget_iff_cospanLimits.2
    intro d
    let eH := uliftHornIso.{u + 1, v} 2 2
    let d₀ := ff.preimage (eH.hom ≫ d)
    obtain ⟨x₀, hx₀⟩ := (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hPB_B) d₀
    let c₀ := (simplicialOvercategoryVertexEquiv d₀ x₀).val
    have hc₀base : simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫ c₀ = d₀ :=
      (simplicialOvercategoryVertexEquiv d₀ x₀).property
    have hc₀lim : IsLimitDiagram c₀ := (isInfinityLimit_iff_isLimitDiagram d₀ x₀).1 hx₀
    let c := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max (u + 1) v}) ×ₘ eH.inv) ≫
      liftLeftCone.{u + 1, v} c₀
    have hcbase : simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{max (u + 1) v}) ≫ c = d := by
      dsimp only [c]
      change simplicialJoinInr Δ[0] _ ≫
        simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ eH.inv) ≫ liftLeftCone.{u + 1, v} c₀ = d
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
      change eH.inv ≫ simplicialLeftConeDiagram.app
        ((SSet.uliftFunctor.{v, u + 1}).obj (Λ[2, 2] : SSet.{u + 1})) ≫
        liftLeftCone.{u + 1, v} c₀ = d
      rw [liftLeftCone_diagram, hc₀base, ff.map_preimage, Iso.inv_hom_id_assoc]
    let v0 := (simplicialOvercategoryVertexEquiv d).symm ⟨c, hcbase⟩
    refine ⟨v0, (isInfinityLimit_iff_isLimitDiagram d v0).2 ?_⟩
    rw [Equiv.apply_symm_apply]
    exact (isLimitDiagram_iff_of_iso eH.symm _).1 ((isLimitDiagram_liftLeftCone_iff c₀).2 hc₀lim)
  have hColimFB : PresheafAmbient.AdmitsSmallColimits.{u} (F.obj B) :=
    ulift_admitsSmallColimits.{u, v} hColimB
  intro K hK
  have hInfColimFB : ∀ d : K ⟶ F.obj B, ∃ c, IsInfinityColimit d c := fun d ↦ by
    obtain ⟨q, hq, hc⟩ := hColimFB d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]
  refine (hasUniversalColimitsOfShape_iff_cartesianTransformation hPB_FB hInfColimFB).2 ?_
  intro α hα hColim1
  let : FunctorToTypes.Small.{u + 1} K := fun m ↦ by
    let : Small.{u} (K.obj m) := hK m
    exact Small.mk' ((equivShrink (K.obj m)).trans Equiv.ulift.{u + 1}.symm)
  let J := FunctorToTypes.shrink.{u + 1} K
  let e := IndAmbient.shrinkLiftIso.{u + 1, v} K
  let : FunctorToTypes.Small.{u} J := fun m ↦
    small_of_injective ((e.app m).toEquiv.injective.comp ULift.up_injective)
  let α' : simplicialRightCone (F.obj J) ⟶ F.obj ((ihom (Δ[1] : SSet.{u + 1})).obj B) :=
    simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{max (u + 1) v})) ≫ α ≫ eArr.inv
  let α₀ : simplicialRightCone J ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj B :=
    IndAmbient.descendCone.{u + 1, v} α'
  have hLift : IndAmbient.liftCone.{u + 1, v} α₀ = α' := IndAmbient.liftCone_descendCone α'
  have hEnd (i : Fin 2) :
      IndAmbient.liftCone.{u + 1, v} (α₀ ≫ arrowEndpoint B i) =
        simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{max (u + 1) v})) ≫
          α ≫ arrowEndpoint (F.obj B) i := by
    dsimp only [IndAmbient.liftCone]
    rw [Functor.map_comp, ← Category.assoc]
    change IndAmbient.liftCone.{u + 1, v} α₀ ≫ F.map (arrowEndpoint B i) = _
    rw [hLift, ← IndAmbient.liftArrows_endpoint B i]
    dsimp only [α', eArr]
    simp only [Category.assoc, asIso_inv, IsIso.inv_hom_id_assoc]
    rfl
  have hα₀cart : IsCartesianTransformation α₀ := by
    rw [isCartesianTransformation_iff_cartesianEdges]
    intro γ
    apply (ulift_isCartesianEdge_arrowTarget_iff.{u + 1, v} (γ ≫ α₀)).1
    have hγ :
        (uliftStdIso.{u + 1, v} ⦋1⦌).inv ≫ F.map (γ ≫ α₀) ≫ IndAmbient.liftArrows.{u + 1, v} B =
          ((uliftStdIso.{u + 1, v} ⦋1⦌).inv ≫ F.map γ ≫
            (uliftJoinStdIso.{u + 1, v} J ⦋0⦌).hom ≫
            simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{max (u + 1) v}))) ≫ α := by
      have hLift' : F.map α₀ = (uliftJoinStdIso.{u + 1, v} J ⦋0⦌).hom ≫ α' := by
        rw [← hLift]; dsimp only [IndAmbient.liftCone]; rw [Iso.hom_inv_id_assoc]
      rw [Functor.map_comp, Category.assoc, hLift', Category.assoc]
      dsimp only [α', eArr]
      simp only [Category.assoc, asIso_inv, IsIso.inv_hom_id, Category.comp_id]
    rw [hγ]
    exact (isCartesianTransformation_iff_cartesianEdges α).1 hα _
  have hColim1₀ : IsColimitDiagram (α₀ ≫ arrowEndpoint B 1) := by
    rw [← IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, v}, hEnd 1]
    exact (isColimitDiagram_iff_of_iso e _).1 hColim1
  have hInfColimB : ∀ d : J ⟶ B, ∃ c, IsInfinityColimit d c := fun d ↦ by
    obtain ⟨q, hq, hc⟩ := hColimB d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]
  have hColim0₀ : IsColimitDiagram (α₀ ≫ arrowEndpoint B 0) :=
    (hasUniversalColimitsOfShape_iff_cartesianTransformation hPB_B hInfColimB).1
      (hUnivB J) α₀ hα₀cart hColim1₀
  exact (isColimitDiagram_iff_of_iso e _).2
    (hEnd 0 ▸ (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, v} _).2 hColim0₀)

private theorem ulift_hasCartesianArrowPushouts {B : SSet.{u}} [B.Quasicategory]
    (hB : HasCartesianArrowPushouts B) :
    HasCartesianArrowPushouts ((SSet.uliftFunctor.{v, u}).obj B) := by
  let F := SSet.uliftFunctor.{v, u}
  let ff := fullyFaithfulSSetULift.{u, v}
  let : (F.obj B).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff B).2 inferInstance
  let : IsIso (IndAmbient.liftArrows.{u, v} B) := IndAmbient.isIso_liftArrows B
  let eArr := asIso (IndAmbient.liftArrows.{u, v} B)
  let : ((ihom (Δ[1] : SSet.{u})).obj B).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (F.obj ((ihom (Δ[1] : SSet.{u})).obj B)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom (Δ[1] : SSet.{max u v})).obj (F.obj B)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let eSq := uliftSquareIso.{u, v}
  let e1 := uliftStdIso.{u, v} ⦋1⦌
  intro s hs hNorth hWest
  let s₀ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj B :=
    ff.preimage (eSq.hom ≫ s ≫ eArr.inv)
  have hs₀_eq : s = eSq.inv ≫ F.map s₀ ≫ eArr.hom := by
    dsimp only [s₀]
    rw [ff.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  have hPush₀ : IsPushoutSquare s₀ := by
    rw [← ulift_isPushoutSquare_iff.{u, v} s₀]
    have hEq : eSq.inv ≫ F.map s₀ = s ≫ eArr.inv := by
      rw [hs₀_eq]; simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hEq, IsPushoutSquare, ← Category.assoc]
    exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso eArr.inv) _).2 hs
  have hHoriz (i : Fin 2) :
      arrowSquareHorizontal i ≫ s =
        e1.inv ≫ F.map (arrowSquareHorizontal i ≫ s₀) ≫ IndAmbient.liftArrows.{u, v} B := by
    rw [Functor.map_comp, Category.assoc, hs₀_eq]
    simp only [← Category.assoc]
    congr 1
  have hVert (i : Fin 2) :
      arrowSquareVertical i ≫ s =
        e1.inv ≫ F.map (arrowSquareVertical i ≫ s₀) ≫ IndAmbient.liftArrows.{u, v} B := by
    rw [Functor.map_comp, Category.assoc, hs₀_eq]
    simp only [← Category.assoc]
    congr 1
  have hN₀ : IsCartesianEdge (arrowEndpoint B 1) (arrowSquareHorizontal 0 ≫ s₀) :=
    (ulift_isCartesianEdge_arrowTarget_iff.{u, v} _).1 (hHoriz 0 ▸ hNorth)
  have hW₀ : IsCartesianEdge (arrowEndpoint B 1) (arrowSquareVertical 0 ≫ s₀) :=
    (ulift_isCartesianEdge_arrowTarget_iff.{u, v} _).1 (hVert 0 ▸ hWest)
  obtain ⟨hS₀, hE₀⟩ := hB s₀ hPush₀ hN₀ hW₀
  exact ⟨hHoriz 1 ▸ (ulift_isCartesianEdge_arrowTarget_iff.{u, v} _).2 hS₀,
    hVert 1 ▸ (ulift_isCartesianEdge_arrowTarget_iff.{u, v} _).2 hE₀⟩

/-- `PresheafAmbient.presheaves.{u, v} C` admits all `u`-small colimits. -/
theorem presheaves_admitsSmallColimits (C : SSet.{u}) :
    PresheafAmbient.AdmitsSmallColimits.{u} (PresheafAmbient.presheaves.{u, v} C) :=
  ulift_admitsSmallColimits.{u, v} fun {_} _ d ↦ exists_colimitDiagram_functorSpaces d

/-- `PresheafAmbient.presheaves.{u, v} C` has universal `u`-small colimits. -/
theorem presheaves_hasSmallUniversalColimits (C : SSet.{u}) :
    HasSmallUniversalColimits.{max (u + 1) v, u} (PresheafAmbient.presheaves.{u, v} C) :=
  ulift_hasSmallUniversalColimits.{u, v}
    (fun {_} _ d ↦ exists_colimitDiagram_functorSpaces d)
    (functorSpaces_hasSmallUniversalColimits ((SSet.uliftFunctor.{u + 1, u}).obj C.op))

/-- `PresheafAmbient.presheaves.{u, v} C` satisfies Clause (2) of HTT Proposition 6.1.3.10. -/
theorem presheaves_hasCartesianArrowPushouts (C : SSet.{u}) :
    HasCartesianArrowPushouts (PresheafAmbient.presheaves.{u, v} C) :=
  ulift_hasCartesianArrowPushouts.{u + 1, v}
    (functorSpaces_hasCartesianArrowPushouts ((SSet.uliftFunctor.{u + 1, u}).obj C.op))

/-! ### HTT Proposition 6.1.3.10 -/

/-- **HTT Proposition 6.1.3.10(1).** Small colimits in an ∞-topos are universal.

This is strictly stronger than `IsInfinityTopos.hasSmallUniversalColimits` from
`HigherToposTheory.Chapter6.SliceGeometricMorphism`, which is the special case `v = u + 1`
(`X : SSet.{u + 1}`): here the ambient universe `max (u + 1) v` is arbitrary. -/
theorem IsInfinityTopos.hasSmallUniversalColimits_anyUniverse {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : HasSmallUniversalColimits.{max (u + 1) v, u} X := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨C, -, L, R, hAdj, hR, hL, -⟩ := id hX
  refine hAdj.hasUniversalColimits_smallShapes_of_leftExact hR hL (fun J _ p ↦ ?_)
    (presheaves_hasSmallUniversalColimits.{u, v} C)
  obtain ⟨q, hq, hc⟩ := presheaves_admitsSmallColimits.{u, v} C p
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨q, hq⟩,
    (isInfinityColimit_iff_isColimitDiagram p _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

/-- **HTT Proposition 6.1.3.10(2), Cartesian edge form.** For every pushout square in the arrow
∞-category `Fun(Δ¹, X)` of an ∞-topos `X`, if the two incoming legs (`arrowSquareHorizontal 0`
and `arrowSquareVertical 0`) are Cartesian edges for target evaluation, then the two outgoing legs
(`arrowSquareHorizontal 1` and `arrowSquareVertical 1`) are also Cartesian. -/
theorem IsInfinityTopos.hasCartesianArrowPushouts {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : HasCartesianArrowPushouts X := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨C, -, L, R, hAdj, hR, hL, -⟩ := id hX
  exact hAdj.hasCartesianArrowPushouts_of_leftExact hR hL
    (fun d ↦ presheaves_admitsSmallColimits.{u, v} C d)
    (presheaves_hasCartesianArrowPushouts.{u, v} C)

/-- **HTT Proposition 6.1.3.10(2), Cartesian transformation form.** For every pushout square
`s : Δ¹ ⊗ Δ¹ ⟶ Fun(Δ¹, X)` in the arrow ∞-category of an ∞-topos `X`, if its two incoming legs
are Cartesian transformations, then so are its two outgoing legs. -/
theorem IsInfinityTopos.isCartesianTransformation_of_pushoutSquare {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X)
    (s : (Δ[1] : SSet.{max (u + 1) v}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{max (u + 1) v})).obj X)
    (hs : IsPushoutSquare s)
    (hNorth : IsCartesianTransformation (arrowSquareHorizontal 0 ≫ s))
    (hWest : IsCartesianTransformation (arrowSquareVertical 0 ≫ s)) :
    IsCartesianTransformation (arrowSquareHorizontal 1 ≫ s) ∧
      IsCartesianTransformation (arrowSquareVertical 1 ≫ s) := by
  let : X.Quasicategory := hX.quasicategory
  have hp : IsCartesianFibration (arrowEndpoint X 1) :=
    (hX.hasSmallUniversalColimits_anyUniverse (Δ[0] : SSet.{max (u + 1) v})).1
  obtain ⟨hS, hE⟩ := hX.hasCartesianArrowPushouts s hs
    ((isCartesianTransformation_edge_iff hp _).1 hNorth)
    ((isCartesianTransformation_edge_iff hp _).1 hWest)
  exact ⟨(isCartesianTransformation_edge_iff hp _).2 hS,
    (isCartesianTransformation_edge_iff hp _).2 hE⟩

/-- **HTT Proposition 6.1.3.10.** Every ∞-topos has universal small colimits, and in its arrow
∞-category Cartesian transformations are stable under pushout. -/
theorem IsInfinityTopos.universalColimits_and_cartesianArrowPushouts {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) :
    HasSmallUniversalColimits.{max (u + 1) v, u} X ∧ HasCartesianArrowPushouts X :=
  ⟨hX.hasSmallUniversalColimits_anyUniverse, hX.hasCartesianArrowPushouts⟩

end

end HigherToposTheory
