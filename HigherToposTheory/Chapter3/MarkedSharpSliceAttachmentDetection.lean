module

public import HigherToposTheory.Chapter3.MarkedSliceSharpAttachment
public import HigherToposTheory.Chapter3.MarkedPresheafSharpAttachmentComparison
public import HigherToposTheory.Chapter3.MarkedSharpSliceRestrictionPasting
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing
import all HigherToposTheory.Chapter3.MarkedPresheafSharpAttachmentComparison
import all HigherToposTheory.Chapter3.MarkedUnstraighteningRefinedSharpEquivalences
import all HigherToposTheory.Chapter3.MarkedSharpSliceRestrictionPasting

section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {S T A : SSet.{u}} {X Y Z : MarkedSSetOver S} (f : X ⟶ Y) (g : T ⟶ S)

private def sharpPullbackMap : sharpMappingPullback X g ⟶ sharpMappingPullback Y g :=
  Over.homMk (pullback.lift (sharpMappingPullback X g).hom
    (sharpMappingPullbackToOriginal X g ≫ f.left)
    (by rw [Category.assoc, Over.w, (sharpMappingPullback_isPullback X g).w])) (pullback.lift_fst ..)

private theorem sharpPullbackMap_fst :
    (sharpPullbackMap f g).left ≫ sharpMappingPullbackToOriginal Y g =
      sharpMappingPullbackToOriginal X g ≫ f.left := pullback.lift_snd ..

private theorem sharpPullbackMap_edge (p : A ⟶ T) (a : A ⟶ S) (w : p ≫ g = a) :
    (sharpPullbackMap f a).left ≫ sharpMappingPullbackTo Y g p w =
      sharpMappingPullbackTo X g p w ≫ (sharpPullbackMap f g).left := by
  let qX := sharpMappingPullbackTo X g p w
  let qY := sharpMappingPullbackTo Y g p w
  let uX := sharpMappingPullbackToOriginal X g
  let uY := sharpMappingPullbackToOriginal Y g
  let tX := sharpMappingPullbackToOriginal X a
  let tY := sharpMappingPullbackToOriginal Y a
  let c := (sharpPullbackMap f a).left
  let d := (sharpPullbackMap f g).left
  apply (sharpMappingPullback_isPullback Y g).hom_ext
  · change (c ≫ qY) ≫ uY = (qX ≫ d) ≫ uY
    have hX : qX ≫ uX = tX := pullback.lift_snd _ _ _
    have hY : qY ≫ uY = tY := pullback.lift_snd _ _ _
    rw [Category.assoc c, hY, sharpPullbackMap_fst, Category.assoc qX, sharpPullbackMap_fst,
      ← Category.assoc qX, hX]
  · change (c ≫ qY) ≫ (sharpMappingPullback Y g).hom =
      (qX ≫ d) ≫ (sharpMappingPullback Y g).hom
    have hX := (sharpMappingPullbackTo_isPullback X g p w).w
    have hY := (sharpMappingPullbackTo_isPullback Y g p w).w
    rw [Category.assoc c, hY, ← Category.assoc c, Over.w, Category.assoc qX, Over.w]
    exact hX.symm

/-- The original base restriction commutes with precomposition by
the marked pullback of the map between sources. -/
private theorem sharpPullbackMap_apex_natural :
    sharpMapOverBaseRestriction Y Z g ≫ sharpMapOverPrecomp (sharpPullbackMap f g) (sharpMappingPullback Z g) =
      sharpMapOverPrecomp f Z ≫ sharpMapOverBaseRestriction X Z g :=
  sharpMapOverRestriction_precomp (sharpMappingPullback_isPullback Y g)
    (sharpMappingPullback_isPullback X g) (sharpMappingPullback_isPullback Z g)
    f (sharpPullbackMap f g) (sharpPullbackMap_fst f g)

/-- The original local restriction commutes with the same marked
precomposition over the prescribed overlap. -/
private theorem sharpPullbackMap_edge_natural (p : A ⟶ T) (a : A ⟶ S) (w : p ≫ g = a) :
    sharpMapOverPrecomp (sharpPullbackMap f g) (sharpMappingPullback Z g) ≫
        sharpMapOverBaseRestrictionTo X Z g p w =
      sharpMapOverBaseRestrictionTo Y Z g p w ≫
        sharpMapOverPrecomp (sharpPullbackMap f a) (sharpMappingPullback Z a) :=
  (sharpMapOverRestriction_precomp (sharpMappingPullbackTo_isPullback Y g p w)
    (sharpMappingPullbackTo_isPullback X g p w) (sharpMappingPullbackTo_isPullback Z g p w)
    (sharpPullbackMap f g) (sharpPullbackMap f a) (sharpPullbackMap_edge f g p a w)).symm

private theorem sharpMappingPullback_kan {V : MarkedSSetOver S}
    (hZ : markedAnodyne.rlp Z.hom) (g : T ⟶ S) :
    (sharpMapOver (sharpMappingPullback V g) (sharpMappingPullback Z g) : SSet.{u}).KanComplex :=
  (isGreatest_kanSubcomplex_sharpMapOver _
    (markedAnodyne.rlp.of_isPullback (sharpMappingPullback_isPullback Z g) hZ)).1

/-- The actual sharp mapping test detects a Cartesian equivalence across
a monomorphic attachment when its three original pullbacks are
Cartesian equivalences. -/
private theorem isCartesianEquivalence_of_attachment_pullbacks
    {B : SSet.{u}} {i : A ⟶ T} [Mono i] {j : A ⟶ B} {l : T ⟶ S} {r : B ⟶ S}
    (s : IsPushout i j l r)
    (hl : IsCartesianEquivalence (sharpPullbackMap f l))
    (hr : IsCartesianEquivalence (sharpPullbackMap f r))
    (ha : IsCartesianEquivalence (sharpPullbackMap f (i ≫ l))) :
    IsCartesianEquivalence f := by
  apply (isCartesianEquivalence_iff_sharpMapOverPrecomp f).2
  intro W p hp
  let Z := MarkedSSetOver.mk (natural p hp) p
  have hZ : markedAnodyne.rlp Z.hom := rlp_markedAnodyne_naturalHom hp
  have hU₀ : (sharpMapOver Y Z : SSet.{u}).KanComplex := (isGreatest_kanSubcomplex_sharpMapOver Y hZ).1
  have hV₀ : (sharpMapOver X Z : SSet.{u}).KanComplex := (isGreatest_kanSubcomplex_sharpMapOver X hZ).1
  let : (sharpMapOver Y Z : SSet.{u}).KanComplex := hU₀
  let : (sharpMapOver X Z : SSet.{u}).KanComplex := hV₀
  let : (sharpMapOver (sharpMappingPullback Y l) (sharpMappingPullback Z l) : SSet.{u}).KanComplex :=
    sharpMappingPullback_kan hZ l
  let : (sharpMapOver (sharpMappingPullback Y r) (sharpMappingPullback Z r) : SSet.{u}).KanComplex :=
    sharpMappingPullback_kan hZ r
  let : (sharpMapOver (sharpMappingPullback Y (i ≫ l)) (sharpMappingPullback Z (i ≫ l)) : SSet.{u}).KanComplex :=
    sharpMappingPullback_kan hZ (i ≫ l)
  let : (sharpMapOver (sharpMappingPullback X l) (sharpMappingPullback Z l) : SSet.{u}).KanComplex :=
    sharpMappingPullback_kan hZ l
  let : (sharpMapOver (sharpMappingPullback X r) (sharpMappingPullback Z r) : SSet.{u}).KanComplex :=
    sharpMappingPullback_kan hZ r
  let : (sharpMapOver (sharpMappingPullback X (i ≫ l)) (sharpMappingPullback Z (i ≫ l)) : SSet.{u}).KanComplex :=
    sharpMappingPullback_kan hZ (i ≫ l)
  let hY := isHomotopyCartesian_sharpMapOverBaseRestriction Y Z hZ s
  let hX := isHomotopyCartesian_sharpMapOverBaseRestriction X Z hZ s
  have hLoc {T' : SSet.{u}} (a : T' ⟶ S) (h : IsCartesianEquivalence (sharpPullbackMap f a)) :
      simplicialGeometricWeakEquivalences (sharpMapOverPrecomp (sharpPullbackMap f a)
        (sharpMappingPullback Z a)) :=
    geometricWeakEquivalence_sharpMapOver_of_cartesianEquivalence _ h
      (markedAnodyne.rlp.of_isPullback (sharpMappingPullback_isPullback Z a) hZ)
  have hf := (geometricWeakEquivalence_sharpAttachmentApex hY.toCommSq hX.toCommSq
    (sharpMapOverPrecomp f Z) (sharpMapOverPrecomp (sharpPullbackMap f l) (sharpMappingPullback Z l))
    (sharpMapOverPrecomp (sharpPullbackMap f r) (sharpMappingPullback Z r))
    (sharpMapOverPrecomp (sharpPullbackMap f (i ≫ l)) (sharpMappingPullback Z (i ≫ l)))
    (sharpPullbackMap_apex_natural f l) (sharpPullbackMap_apex_natural f r)
    (sharpPullbackMap_edge_natural f l i (i ≫ l) rfl)
    (sharpPullbackMap_edge_natural f r j (i ≫ l) s.w.symm)
    (hLoc l hl) (hLoc r hr) (hLoc (i ≫ l) ha) hX).1 hY
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hf)

end
end HigherToposTheory.MarkedSSet
