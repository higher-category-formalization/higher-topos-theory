module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexTriangles
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictWitness
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftPush
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange

/-!
HTT 6.3.5.13 (b″), p. 625. Pasting the two faces of the terminal shift
square, following Keima Akasaka (Hub #4060, comment 8021263839).
-/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v
namespace HigherToposTheory.ShiftSection
open ProperGeometricMorphisms IntervalCorrespondence
noncomputable section

/-- The joined face equations run from the common source to the two
composites, with the diagonal followed by the inverse face comparison.
The upper path starts with the remaining arrow in the final fiber. -/
private theorem pasteCellPoint {C : Type u} [Category.{v} C]
    {a b c d l h z : C} (w : a ⟶ b) (k : a ⟶ c) (i : c ⟶ l)
    (r : b ⟶ d) (g : d ⟶ h) (lower : l ≅ z) (upper : h ≅ z)
    (diagonal : a ⟶ z)
    (hl : k ≫ i = diagonal ≫ lower.inv)
    (hu : (w ≫ r) ≫ g = diagonal ≫ upper.inv) :
    (k ≫ i) ≫ (lower ≪≫ upper.symm).hom = w ≫ r ≫ g := by
  rw [hl, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    ← hu, Category.assoc]

-- The last fiber map can move the endpoint even with trivial face comparisons.
example {C : Type u} [Category.{v} C] {a b : C} (w : a ⟶ b) :
    (w ≫ 𝟙 b) ≫ (Iso.refl b ≪≫ (Iso.refl b).symm).hom = w ≫ 𝟙 b ≫ 𝟙 b :=
  pasteCellPoint w w (𝟙 b) (𝟙 b) (𝟙 b) (.refl b) (.refl b) w rfl (by simp)

open PointwiseKanExtension BicartesianDualClassification

section
variable {U V W Z : SSet.{v}} {X Y M N : SSet.{u}}
    {I : HomotopyCategory U ⥤ HomotopyCategory W}
    {G : HomotopyCategory U ⥤ HomotopyCategory V}
    {J : HomotopyCategory V ⥤ HomotopyCategory Z}
    {L : HomotopyCategory W ⥤ HomotopyCategory Z}
    {i : HomotopyCategory X ⥤ HomotopyCategory M}
    {g : HomotopyCategory X ⥤ HomotopyCategory Y}
    {r : HomotopyCategory Y ⥤ HomotopyCategory N}
    {k : HomotopyCategory M ⥤ HomotopyCategory N}
    {d : HomotopyCategory X ⥤ HomotopyCategory N}
    (lower : i ⋙ k ≅ d) (upper : g ⋙ r ≅ d) (w : I ⋙ L ⟶ G ⋙ J)

/-- The joint conjugation equation with its two pointwise face premises. -/
private def CellPaste : Prop :=
    let θ := lower ≪≫ upper.symm
    ∀ (A : HomotopyCategory U ⥤ HomotopyCategory X)
      (B : HomotopyCategory V ⥤ HomotopyCategory Y)
      (C : HomotopyCategory W ⥤ HomotopyCategory M)
      (D : HomotopyCategory Z ⥤ HomotopyCategory N)
      (ci : I ⋙ C ≅ A ⋙ i) (cg : G ⋙ B ≅ A ⋙ g)
      (cr : J ⋙ D ≅ B ⋙ r) (ck : L ⋙ D ≅ C ⋙ k),
      (∀ x : U _⦋0⦌,
        let y := HomotopyCategory.mk x
        ∃ diagonal : D.obj (L.obj (I.obj y)) ⟶ d.obj (A.obj y),
          ck.hom.app (I.obj y) ≫ k.map (ci.hom.app y) = diagonal ≫ lower.inv.app (A.obj y) ∧
          (D.map (w.app y) ≫ cr.hom.app (G.obj y)) ≫ r.map (cg.hom.app y) =
            diagonal ≫ upper.inv.app (A.obj y)) →
      (Functor.whiskerLeft I ck.hom ≫ Functor.whiskerRight ci.hom k) ≫
        Functor.whiskerLeft A θ.hom =
      Functor.whiskerRight w D ≫ Functor.whiskerLeft G cr.hom ≫ Functor.whiskerRight cg.hom r

private theorem cellPaste_of_faces : CellPaste lower upper w := by
  intro A B C D ci cg cr ck faces
  apply NatTrans.ext
  funext y
  induction y using HomotopyCategory.rec with
  | mk x =>
    obtain ⟨diagonal, hl, hu⟩ := faces x
    exact pasteCellPoint _ _ _ _ _ (lower.app (A.obj (HomotopyCategory.mk x))) (upper.app (A.obj (HomotopyCategory.mk x)))
      diagonal hl hu

end

/-- Read the four Cartesian lifts in classifier coordinates A, B, C, D.
At each vertex the same diagonal is used on both faces. The right lift
is preceded in classifier coordinates by the image of the fiber map w.
The result compares the entire transposed cell with the original square. -/
private theorem transportCell_paste
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})) (e : Δ[1] ⟶ Base.{u + 2})
    {M' M : SSet.{v}} (P : M' ⟶ M) (f : M ⟶ Δ[1])
    (hf : IsCartesianFibration f) (hf' : IsCartesianFibration (P ≫ f))
    {R : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    {K : correspondenceFiber (P ≫ f) 1 ⟶ correspondenceFiber (P ≫ f) 0}
    (hr : (strictIntervalCorrespondence f).IsAssociatedRight R)
    (hk : (strictIntervalCorrespondence (P ≫ f)).IsAssociatedRight K)
    {B₀ : VerticalRight P f 0} {B₁ : VerticalRight P f 1}
    (a₀ : mapHomotopyCategory (correspondenceFiberMap P f 0) ⊣ mapHomotopyCategory B₀)
    (a₁ : mapHomotopyCategory (correspondenceFiberMap P f 1) ⊣ mapHomotopyCategory B₁) :
    let s := reverseShift (shiftOpSquare X e)
    CellPaste (legIso (lTopSqDownComp s)) (legIso (lTopSqAcrossComp s))
      (transportCell P f hf hf' hr hk a₀ a₁) := by
  intro s
  exact cellPaste_of_faces _ _ _

open Limits MonoidalCategory CartesianMonoidalCategory

/-- Apply the paste with the precise row choices and column adjunctions
of EtaleTransportSquare, for every lifted cylinder over the shift. -/
private theorem shiftCell_paste
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
    (hq : IsBicartesianFibration q)
    (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
    (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
    (hc : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H)) :
      let P := transport q e H h
      let f := pullback.snd q (row e 1)
      let hf : IsCartesianFibration f :=
        isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
      let hf' : IsCartesianFibration (P ≫ f) := by
        unfold P f
        rw [transport_proj]
        exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
      let a := verticalAdjunction q e hq H h h₀ hc
      let R := rightTransport f hf
      let R' := rightTransport (P ≫ f) hf'
      let w := transportCell P f hf hf' R.choose_spec R'.choose_spec
        (a 0).2 (a 1).2
      let s := reverseShift (shiftOpSquare X e)
      CellPaste (legIso (lTopSqDownComp s)) (legIso (lTopSqAcrossComp s)) w := by
  intro P f hf hf' a R R' w s
  exact transportCell_paste X e P f hf hf' R.choose_spec R'.choose_spec (a 0).2 (a 1).2

end
end HigherToposTheory.ShiftSection
