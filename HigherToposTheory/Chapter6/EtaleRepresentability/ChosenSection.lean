module

import all HigherToposTheory.Chapter6.EtaleRepresentability.PrismLifting
import all HigherToposTheory.Chapter6.EtaleRepresentability.InitialComparison
import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaCoordinates
import all HigherToposTheory.Chapter6.EtaleRepresentability.TerminalEvaluation
import all HigherToposTheory.Chapter6.EtaleRepresentabilityTransport
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIsoCore
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TwoCylinderCoherence
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter7.YonedaPathComponents
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import all HigherToposTheory.Chapter6.EtaleRepresentability.TerminalChart
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison

section
open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.EtaleRepresentableUniversal
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v
namespace HigherToposTheory.EtaleRepresentabilityAssembly.GenericPoint
noncomputable section
local notation "mk₀" => SSet.HomotopyCategory.mk

/-! HTT 6.3.5.25, pp. 630–631. Fix the section of G before choosing
the object representing its fiber. Compare the terminal component of
the tautological square with that very section. -/

variable {X : SSet.{u+1}} (hX : IsInfinityTopos.{u,u+1} X)
  {T : X _⦋0⦌} (ht : IsFinal X T)
  {tX : (largeSheaves.{u} X : SSet.{u+2}) _⦋0⦌}
  (htX : IsFinal (largeSheaves.{u} X : SSet.{u+2}) tX)
  (b : mk₀ (rep hX) ≅ mk₀ (rep hX))
  {H G : (lTopSheaves.{u} : SSet.{u+2}) _⦋0⦌}
  (k : Edge tX ((lTopSheafRestriction hX).app (op ⦋0⦌) H))

/-- Restriction along the corrected section is precomposition by b
in the terminal Yoneda coordinates. -/
private theorem coordinates (m : mk₀ (rep hX) ⟶ mk₀ H) :
    (finalYoneda hX ht htX).homEquiv
      (homMk (correctedSection hX ht htX b) ≫ (res hX).map m) =
    (terminalYoneda hX ht).homEquiv (b.hom ≫ m) := by
  let Y := finalYoneda hX ht htX
  have h : Y.homEquiv (homMk (correctedSection hX ht htX b)) =
      (terminalYoneda hX ht).homEquiv b.hom :=
    (Y.homEquiv_eq _).trans (correctedAtFinal hX ht htX b _)
  exact (Y.homEquiv_comp _ _).trans ((congrArg
    ((evalLargeSheafπ₀ X T).map ((res hX).map m)) h).trans
      ((terminalYoneda hX ht).homEquiv_comp m b.hom).symm)

/-- The reverse class comes from initiality at k. Its two inverse laws
use the terminal Yoneda bijection and the stabilizer at k respectively. -/
private theorem comparison
    (back : ∃ s : mk₀ H ⟶ mk₀ (rep hX),
      homMk k ≫ (res hX).map s = homMk (correctedSection hX ht htX b))
    (fixK : ∀ m : mk₀ H ⟶ mk₀ H, homMk k ≫ (res hX).map m = homMk k → m = 𝟙 _) :
    ∃ r : mk₀ (rep hX) ≅ mk₀ H,
      homMk (correctedSection hX ht htX b) ≫ (res hX).map r.hom = homMk k := by
  let Y := finalYoneda hX ht htX
  let Z := terminalYoneda hX ht
  let r : mk₀ (rep hX) ⟶ mk₀ H :=
    b.inv ≫ Z.homEquiv.symm (Y.homEquiv (homMk k))
  have hr : homMk (correctedSection hX ht htX b) ≫ (res hX).map r = homMk k := by
    apply Y.homEquiv.injective
    refine (coordinates hX ht htX b r).trans ?_
    unfold r
    rw [b.hom_inv_id_assoc]
    exact Z.homEquiv.apply_symm_apply _
  obtain ⟨s, hs⟩ := back
  have hrs : r ≫ s = 𝟙 _ := by
    apply (cancel_epi b.hom).mp
    apply Z.homEquiv.injective
    erw [← coordinates hX ht htX b (r ≫ s), ← coordinates hX ht htX b (𝟙 _),
      Functor.map_comp, ← Category.assoc, hr, hs, (res hX).map_id, Category.comp_id]
    rfl
  have hsr : s ≫ r = 𝟙 _ := by
    apply fixK
    erw [Functor.map_comp, ← Category.assoc, hs, hr]
  exact ⟨⟨r, s, hrs, hsr⟩, hr⟩

/-- Realize the composite with the chosen representing edge g₀. The
equation on the right is in the form used by the point-selection proof. -/
private theorem realize (r : mk₀ (rep hX) ≅ mk₀ H)
    (hr : homMk (correctedSection hX ht htX b) ≫ (res hX).map r.hom = homMk k)
    (g₀ : Edge (rep hX) G) (hg₀ : IsIso (homMk g₀)) :
    ∃ g : Edge H G, homMk g = r.inv ≫ homMk g₀ ∧ IsIso (homMk g) ∧
      homMk k ≫ homMk (g.map (lTopSheafRestriction hX)) =
        homMk (correctedSection hX ht htX b) ≫ homMk (g₀.map (lTopSheafRestriction hX)) := by
  obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom (r.inv ≫ homMk g₀)
  refine ⟨g, hg, ?_, ?_⟩
  · erw [hg]
    infer_instance
  · erw [← mapHomotopyCategory_map_homMk, ← mapHomotopyCategory_map_homMk, hg, ← hr,
      Category.assoc, ← Functor.map_comp, r.hom_inv_id_assoc]
    rfl


/-- A triangle fixing a lifts to an endomorphism of its given comma point.
Projecting the identity class proves uniqueness on the original object B. -/
private theorem fixes_of_initial {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (R : C ⟶ D) {j : D _⦋0⦌} {B : C _⦋0⦌} (a : Edge j (R.app (op ⦋0⦌) B))
    (ha : IsInitial _ (GenericLift.point R a))
    (m : mk₀ B ⟶ mk₀ B) (hm : homMk a ≫ (mapHomotopyCategory R).map m = homMk a) :
    m = 𝟙 _ := by
  obtain ⟨e, he⟩ : ∃ e : Edge B B, homMk e = m := exists_edge_of_homotopyCategory_hom m
  rw [← he, mapHomotopyCategory_map_homMk] at hm
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hm
  obtain ⟨l, hl, _⟩ := GenericLift.liftTriangle R (r := e) t
  let p := pullback.snd (underProjection j) R
  let : (pullback (underProjection j) R).Quasicategory :=
    quasicategory_of_leftFibrations (leftFibrations.pullback_snd _ R
      ((isLeftFibration_iff_leftFibrations _).1
        (isLeftFibration_simplicialUndercategoryProjection (SSet.const (X := Δ[0]) j))))
  obtain ⟨hi⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 ha).isInitial_homotopyCategory
  have hp : homMk (l.map p) = 𝟙 _ :=
    (mapHomotopyCategory_map_homMk p l).symm.trans
      ((congrArg (mapHomotopyCategory p).map (hi.hom_ext (homMk l) (𝟙 _))).trans
        ((mapHomotopyCategory p).map_id _))
  have castId {x : C _⦋0⦌} (f : Edge x x) (h : x = B) (hf : f.edge = e.edge)
      (hid : homMk f = 𝟙 _) : homMk e = 𝟙 _ := by
    subst x
    exact (congrArg homMk (show e = f from Edge.ext hf.symm)).trans hid
  exact he.symm.trans (castId (l.map p) (GenericLift.point_proj R a) hl hp)

/-- Project the lower triangle to the reverse class for the comparison. -/
private theorem backOfInitial (hk : IsInitial _ (GenericLift.point (lTopSheafRestriction hX) k)) :
    ∃ s : mk₀ H ⟶ mk₀ (rep hX),
      homMk k ≫ (res hX).map s = homMk (correctedSection hX ht htX b) := by
  obtain ⟨s, ⟨hs⟩⟩ := GenericLift.lower (lTopSheafRestriction hX) (a := k) (K := rep hX)
    hk (correctedSection hX ht htX b)
  refine ⟨homMk s, ?_⟩
  exact (congrArg (homMk k ≫ ·)
    (mapHomotopyCategory_map_homMk (lTopSheafRestriction hX) s)).trans
      (HomotopyCategory.homMk_comp_homMk hs)

/-- Use the specified initial point without changing its underlying edge. -/
private theorem ofInitial (hk : IsInitial _ (GenericLift.point (lTopSheafRestriction hX) k)) :
    ∃ r : mk₀ (rep hX) ≅ mk₀ H,
      homMk (correctedSection hX ht htX b) ≫ (res hX).map r.hom = homMk k :=
  comparison hX ht htX b k (backOfInitial hX ht htX b k hk)
    (fixes_of_initial (lTopSheafRestriction hX) k hk)


/-- At the actual terminal component of the tautological transformation,
the chart gives the stabilizer and the comma point gives the reverse class.
The same g works for every representative of the already selected η. -/
private theorem atTaut [X.Quasicategory] (g₀ : Edge (rep hX) G) (hg₀ : IsIso (homMk g₀)) :
    let j := smallToLargeSheavesObj X T
    let K := (etaleSliceOpFunctor hX ≫ lTopYoneda).app (op ⦋0⦌) (ULift.up T)
    let R := lTopSheafRestriction hX
    let σ := correctedSection hX ht (isFinal_smallToLargeSheavesObj hX ht) b
    ∀ a : Edge j (R.app (op ⦋0⦌) K),
      homMk a = evalNatTrans (tautSliceNatTrans hX) (ULift.up T) →
      ∃ (r : mk₀ (rep hX) ≅ mk₀ K) (g : Edge K G),
        homMk σ ≫ (res hX).map r.hom = homMk a ∧
        homMk g = r.inv ≫ homMk g₀ ∧ IsIso (homMk g) ∧
        homMk a ≫ homMk (g.map R) = homMk σ ≫ homMk (g₀.map R) ∧
        ∀ η : Edge j (R.app (op ⦋0⦌) G), homMk σ ≫ homMk (g₀.map R) = homMk η →
          Nonempty (Edge.CompStruct a (g.map R) η) := by
  intro j K R σ a ha
  have hi : IsInitial _ (GenericLift.point R a) :=
    isInitial_tautSliceNatTrans hX T (GenericLift.point_proj R a)
      ((congrArg homMk (GenericLift.point_arrow R a)).trans ha)
  have fixA (m : mk₀ K ⟶ mk₀ K) (hm : homMk a ≫ (res hX).map m = homMk a) :
      m = 𝟙 _ := by
    apply tautSlice_stabilizer hX T m
    exact (congrArg (· ≫ (res hX).map m) ha.symm).trans (hm.trans ha)
  let hj := isFinal_smallToLargeSheavesObj hX ht
  obtain ⟨r, hr⟩ := comparison hX ht hj b a (backOfInitial hX ht hj b a hi) fixA
  obtain ⟨g, hg, iso, eq⟩ := realize hX ht hj b a r hr g₀ hg₀
  exact ⟨r, g, hr, hg, iso, eq, fun _ hη ↦
    ArrowHomotopyComparison.compStruct_of_homMk_comp_eq (eq.trans hη)⟩


end
end HigherToposTheory.EtaleRepresentabilityAssembly.GenericPoint

end

section
/-! HTT 6.3.5.25, pp. 630–631. Initiality at the source of the given
representative of the tautological square, for GenericLift.withBottom. -/

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentableUniversal
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory.EtaleRepresentabilityAssembly
noncomputable section

/-- Evaluate an actual edge of the arrow category, keeping the underlying
simplex when the endpoints are identified with the values of the diagrams. -/
private theorem firstComponentClass {D : SSet.{v}} [D.Quasicategory]
    {p q : (Δ[1] : SSet.{v}) ⟶ D}
    (c : Edge (functionSpaceVertexEquiv _ _ p) (functionSpaceVertexEquiv _ _ q))
    (k : Edge (p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      (q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (hk : (c.map (arrowEndpoint D 0)).edge = k.edge) :
    evalNatTrans (F := p) (G := q) (homMk c) (stdSimplex.obj₀Equiv.symm 0) = homMk k := by
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{v}) D
  dsimp only [evalNatTrans]
  rw [mapHomotopyCategory_map_homMk]
  exact HigherToposTheory.EtaleRepresentableUniversal.eqToHom_homMk_eqToHom
    (c.map (arrowEndpoint D 0)) k hk
    (mapHo_eval_functorHomotopyObj p (stdSimplex.obj₀Equiv.symm 0)).symm
    (mapHo_eval_functorHomotopyObj q (stdSimplex.obj₀Equiv.symm 0))

variable {X : SSet.{u+1}} [X.Quasicategory] (hX : IsInfinityTopos.{u,u+1} X)

/-- The comma vertex here is the literal pullback point used by the lift. -/
private theorem initialAtPoint25 (V : X _⦋0⦌)
    {j : (largeSheaves.{u} X : SSet.{u+2}) _⦋0⦌}
    {H : (lTopSheaves.{u} : SSet.{u+2}) _⦋0⦌}
    (k : Edge j ((lTopSheafRestriction hX).app (op ⦋0⦌) H))
    (hj : j = smallToLargeSheavesObj X V) (hH : H = pasteObj25 hX V)
    (hk : homMk (k.ofEq hj (congrArg ((lTopSheafRestriction hX).app (op ⦋0⦌)) hH)) =
      evalNatTrans (tautSliceNatTrans hX) (ULift.up V)) :
    IsInitial _ (GenericLift.point (lTopSheafRestriction hX) k) := by
  subst j H
  let R := lTopSheafRestriction hX
  exact isInitial_tautSliceNatTrans hX V (w := GenericLift.point R k)
    (GenericLift.point_proj R k) ((congrArg homMk (GenericLift.point_arrow R k)).trans hk)

variable {U T : X _⦋0⦌} (f : X.Edge U T)

/-- The first endpoint of any representative of the chart supplies the
initiality premise for lifting with the specified bottom triangle. -/
theorem isInitial_pasteChart25
    (c : Edge (functionSpaceVertexEquiv _ _ (pasteLeft25 f))
      (functionSpaceVertexEquiv _ _ (pasteRep25 hX f ≫ lTopSheafRestriction hX)))
    (hc : homMk c = pasteChart25 hX f) :
    IsInitial _ (GenericLift.point (lTopSheafRestriction hX)
      (H := (arrowEndpoint (lTopSheaves.{u} : SSet.{u+2}) 0).app (op ⦋0⦌)
        (functionSpaceVertexEquiv _ _ (pasteRep25 hX f)))
      (c.map (arrowEndpoint _ 0))) := by
  let V := (pasteBase25 f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  refine initialAtPoint25 hX V.down _
    (eval_functorHomotopyObj (pasteLeft25 f) (stdSimplex.obj₀Equiv.symm 0))
    (eval_functorHomotopyObj (pasteRep25 hX f) (stdSimplex.obj₀Equiv.symm 0)) ?_
  refine Eq.trans (b := evalNatTrans (F := pasteLeft25 f)
    (G := pasteRep25 hX f ≫ lTopSheafRestriction hX) (homMk c) (stdSimplex.obj₀Equiv.symm 0)) ?_ ?_
  · symm
    apply firstComponentClass
    rfl
  rw [hc]
  have h := evalNatTrans_natTransWhiskerLeft (pasteBase25 f) rfl rfl
    (tautSliceNatTrans hX) (stdSimplex.obj₀Equiv.symm 0)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact h


end
end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
/-! HTT 6.3.5.25, pp. 630–631. Lift the square of the chosen fiber along
the tautological chart, keeping the equivalence giving the section and
the comparison simplex for the two actual squares. -/

open CategoryTheory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentableUniversal
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentabilityAssembly
noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
  {X : SSet.{u + 1}} [X.Quasicategory] {hX : IsInfinityTopos.{u, u + 1} X}
  {T : X _⦋0⦌} {η : Edge (smallToLargeSheavesObj.{u} X T)
    ((lTopSheafRestriction hX).app (op ⦋0⦌) (edgeTgt α))}

/-- The chosen section and its fiber determine a lift with precisely the
prescribed bottom edge. The comparison is a simplex over the chosen chart. -/
private theorem genericAssemble25 (ht : IsFinal X T)
    (d : EtaleFiberData α hX (smallToLargeSheavesObj X T) η) (f : X.Edge d.repObj T)
    (g₀ : Edge (pasteObj25 hX T) (edgeTgt α)) (hi : IsIso (homMk g₀))
    (hη : homMk η = pasteUnit25 hX T ≫ (mapHomotopyCategory (lTopSheafRestriction hX)).map
      (homMk g₀)) :
    let R := lTopSheafRestriction hX
    let D := (largeSheaves.{u} X : SSet.{u + 2})
    ∃ c : Edge (triangleVertex25 (pasteLeft25 f)) (triangleVertex25 (pasteRep25 hX f ≫ R)),
      homMk c = pasteChart25 hX f ∧
    ∃ s : Edge (triangleVertex25 (pasteLeft25 f)) (trianglePost25 R α),
      IsCartesianHom (arrowEndpoint D 1) (homMk s) ∧
      (s.map (arrowEndpoint D 1)).edge = η.edge ∧
      (∃ top : Edge (smallToLargeSheavesObj X d.repObj) (R.app (op ⦋0⦌) (edgeSrc α)),
        (s.map (arrowEndpoint D 0)).edge = top.edge ∧
        homMk top = homMk d.δX ≫ homMk d.topEdge) ∧
      FiberFactorization25 d.δX d.proj d.square s ∧
      eqToHom (congrArg HomotopyCategory.mk (triangleLeft25 f).symm) ≫
        evalNatTrans (F := pasteLeft25 f) (G := α ≫ R)
          (homMk (s.ofEq rfl (functionSpaceVertexEquiv_post α R))) (stdSimplex.obj₀Equiv.symm 1) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (congrArg (R.app (op ⦋0⦌)) (triangleRight25 α))) = homMk η ∧
      ∃ (B : Edge (triangleVertex25 (pasteRep25 hX f)) (triangleVertex25 α))
        (_τ : Edge.CompStruct (chartForLift25 R c) (B.map (GenericLift.post R)) s),
        IsIso (homMk (B.map (arrowEndpoint _ 1))) ∧
        (B.map (arrowEndpoint _ 1)).edge = g₀.edge := by
  intro R D
  let : (lTopSheaves.{u} : SSet.{u + 2}).Quasicategory := HigherToposTheory.LTopUniversalSheafMorphisms.quasicategory_lTopSheaves
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u + 2}) D
  obtain ⟨c, hc⟩ := SliceClassification.exists_homMk_eq (pasteChart25 hX f)
  obtain ⟨s, hcart, hb, htop, hfac, heval, g, hg, hgi, ⟨t⟩⟩ :=
    genericTriangle25 ht d f g₀ hi hη c hc
  obtain ⟨B, τ, hB, _⟩ := GenericLift.withBottom R
    (ρ := triangleVertex25 (pasteRep25 hX f)) (α := triangleVertex25 α)
    (chartForLift25 R c) s (isInitial_pasteChart25 hX f c hc) g t
  refine ⟨c, hc, s, hcart, hb, htop, hfac, heval, B, τ, ?_, ?_⟩
  · rw [hB]
    exact hgi
  · exact (congrArg Edge.edge hB).trans hg


end
end HigherToposTheory.EtaleRepresentabilityAssembly

end
