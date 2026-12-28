module

public import HigherToposTheory.Chapter7.WielandRelCylinder

/-!
# Transport of a pointed null composite

For HTT Warning 7.2.2.31, the first tower map is identified with a map of
products after a pointed change of source. Pull back the nullhomotopy along
that change of source, keeping the same outgoing map.
-/

public section

open CategoryTheory Simplicial SSet

namespace HigherToposTheory.WielandTower

/-- A pointed factorization of `f` through `q` transports a pointed contraction of `q ≫ g`. -/
theorem pointedComposite_transport {X Y Z W : SSet.{0}}
    {x : X _⦋0⦌} {y : Y _⦋0⦌} {w : W _⦋0⦌}
    (p : X ⟶ Y) (hp : p.app _ x = y) (q : Y ⟶ Z) (f : X ⟶ Z) (hf : p ≫ q = f)
    (g : Z ⟶ W) (h : RelCylinder (.ofSimplex y) (q ≫ g) (SSet.const w)) :
    RelCylinder (.ofSimplex x) (f ≫ g) (SSet.const w) := by
  rw [← hf, Category.assoc]
  have hw : (q ≫ g).app _ y = w := by
    simpa using congrArg (fun k => k.app _ ⟨y, Subcomplex.mem_ofSimplex_obj y⟩) h.agree
  let u := RelativeMorphism.ofSimplex₀ p x y hp
  let v := RelativeMorphism.ofSimplex₀ (q ≫ g) y w hw
  obtain ⟨H⟩ := (RelCylinder.iff_homotopy v .const).mp h
  have K := H.precomp u (φψ := SSet.const ⟨w, Subcomplex.mem_ofSimplex_obj w⟩) (by simp)
  have hK := (RelCylinder.iff_homotopy _ _).mpr ⟨K⟩
  change RelCylinder (.ofSimplex x) (p ≫ q ≫ g) (p ≫ SSet.const w) at hK
  rwa [SSet.comp_const] at hK

end HigherToposTheory.WielandTower
