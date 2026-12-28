module

public import HigherToposTheory.Chapter7.WielandRestrictedSpanImage
import all HigherToposTheory.Chapter7.WielandRestrictedSpanImage
public import HigherToposTheory.Chapter7.WielandPointRepresentative
import HigherToposTheory.Chapter7.WielandPointedMaps
import HigherToposTheory.Chapter7.WielandCupAnnihilation
import HigherToposTheory.Chapter7.WielandCupDiagonal
import HigherToposTheory.Chapter7.WielandCupRelative

/-!
# Cup products after restriction

For HTT Warning 7.2.2.31, the two factors need only agree with pullbacks
after restriction. Multiply their witnesses on the base and compare the
products by a cylinder fixed at the restricted vertex.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.RestrictedSpan

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {W V X : SSet.{0}} {w : W _⦋0⦌} {v : V _⦋0⦌} {x : X _⦋0⦌}

set_option maxHeartbeats 800000 in
/-- Classes coming from the base after restriction are closed under cup products. -/
theorem FromBase.cup {π : PMap v x} {q : PMap w v} {p r : ℕ}
    {f : V ⟶ EM p} {g : V ⟶ EM r}
    {hf : f.app _ v = zeroVertex (ZMod 2) p} {hg : g.app _ v = zeroVertex (ZMod 2) r}
    (ha : FromBase π q p (pointRep v f hf)) (hb : FromBase π q r (pointRep v g hg))
    (hc : (cupKCocycles f g).app _ v = zeroVertex (ZMod 2) (p + r)) :
    FromBase π q (p + r) (pointRep v (cupKCocycles f g) hc) := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  obtain ⟨F, rfl⟩ := a.eq_homotopyClass
  obtain ⟨G, rfl⟩ := b.eq_homotopyClass
  have hF := (pointedMapEquiv x _ F).property
  have hG := (pointedMapEquiv x _ G).property
  have hFG := cup_point x F.map G.map hF hG
  refine ⟨pointRep x (cupKCocycles F.map G.map) hFG, ?_⟩
  have hq : q.map.app _ w = v := (pointedMapEquiv w v q).property
  have hπ : π.map.app _ v = x := (pointedMapEquiv v x π).property
  have hx := (congrArg (π.map.app _) hq).trans hπ
  have Hf := pointRep_rel_of_eq w (q.map ≫ f) (q.map ≫ π.map ≫ F.map)
    ((congrArg (f.app _) hq).trans hf) ((congrArg (F.map.app _) hx).trans hF) ha
  have Hg := pointRep_rel_of_eq w (q.map ≫ g) (q.map ≫ π.map ≫ G.map)
    ((congrArg (g.app _) hq).trans hg) ((congrArg (G.map.app _) hx).trans hG) hb
  obtain ⟨H⟩ := (RelCylinder.iff_homotopy
    (RelativeMorphism.ofSimplex₀ (q.map ≫ cupKCocycles f g) w _
      ((congrArg ((cupKCocycles f g).app _) hq).trans hc))
    (RelativeMorphism.ofSimplex₀ (q.map ≫ π.map ≫ cupKCocycles F.map G.map) w _
      ((congrArg ((cupKCocycles F.map G.map).app _) hx).trans hFG))).mp (cup_relative Hf Hg)
  exact H.eq

end HigherToposTheory.WielandTower.RestrictedSpan
