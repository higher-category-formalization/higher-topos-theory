module

public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalPointParameterPasting
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalPointParameterPasting
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalBaseChangeConeMap
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalConeCoherence
import all HigherToposTheory.Chapter3.MarkedStraighteningTensorComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {X T S : SSet.{u}} (r : X ⟶ T) (p : T ⟶ S)

private abbrev pointLabel : coherentRealization.obj (basePoint : SSet.{u}) ⟶
    coherentRealization.obj basePoint := 𝟙 _

private abbrev collapseLeg (r : X ⟶ T) := r ≫ straighteningToPoint T

private abbrev iteratedCollapseLeg (r : X ⟶ T) (p : T ⟶ S) :=
  (r ≫ p) ≫ straighteningToPoint S

private theorem collapseLeg_eq : collapseLeg r = iteratedCollapseLeg r p :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The original change on relative cones obtained by collapsing in two steps,
then applying the identity map of the underlying probe, is direct collapse. -/
private theorem originalPointCone_pasting :
    originalBaseChangeConeMap r p (coherentRealization.map p) (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
      originalBaseChangeConeMap (r ≫ p) (straighteningToPoint S) (collapse S) (𝟙 _)
        pointLabel (Category.id_comp _).symm ≫
      coherentRelativeConeMap (𝟙 X) ((Category.id_comp _).trans (collapseLeg_eq r p)) pointLabel =
    originalBaseChangeConeMap r (straighteningToPoint T) (collapse T) (𝟙 _)
      pointLabel (Category.id_comp _).symm := by
  let i := coherentRealization.map p
  let j := collapse S
  let k := collapse T
  let θ : coherentRealization.obj (basePoint : SSet.{u}) ⟶ coherentRealization.obj basePoint := pointLabel
  let q := straighteningToPoint S
  let t := straighteningToPoint T
  let h : coherentRealization.map p ≫ 𝟙 _ = 𝟙 _ ≫ i :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  let g : coherentRealization.map q ≫ θ = 𝟙 _ ≫ j := (Category.id_comp _).symm
  let e : coherentRealization.map t ≫ θ = 𝟙 _ ≫ k := (Category.id_comp _).symm
  let u := originalBaseChangeConeMap r p i (𝟙 _) (𝟙 _) h
  let v := originalBaseChangeConeMap (r ≫ p) q j (𝟙 _) θ g
  let w := originalBaseChangeConeMap r t k (𝟙 _) θ e
  let s := coherentRelativeConeMap (𝟙 X) ((Category.id_comp _).trans (collapseLeg_eq r p)) θ
  have hu₀ : coneFree r (𝟙 _) ≫ u = coneFree (r ≫ p) (𝟙 _) :=
    originalBaseChangeConeMap_inl r p i (𝟙 _) (𝟙 _) h
  have hv₀ : coneFree (r ≫ p) (𝟙 _) ≫ v = coneFree ((r ≫ p) ≫ q) θ :=
    originalBaseChangeConeMap_inl (r ≫ p) q j (𝟙 _) θ g
  have hw₀ : coneFree r (𝟙 _) ≫ w = coneFree (r ≫ t) θ :=
    originalBaseChangeConeMap_inl r t k (𝟙 _) θ e
  have hs₀ : coneFree ((r ≫ p) ≫ q) θ ≫ s = coneFree (r ≫ t) θ := by
    unfold coneFree s
    rw [coherentRelativeConeMap_coneLeg, ← prod_id, simplicialJoinBifunctor.map_id,
      coherentRealization.map_id, Category.id_comp]
  have hu₁ : coherentRelativeConeBase r (𝟙 _) ≫ u = i ≫ coherentRelativeConeBase (r ≫ p) (𝟙 _) :=
    originalBaseChangeConeMap_base r p i (𝟙 _) (𝟙 _) h
  have hv₁ : coherentRelativeConeBase (r ≫ p) (𝟙 _) ≫ v =
      j ≫ coherentRelativeConeBase ((r ≫ p) ≫ q) θ :=
    originalBaseChangeConeMap_base (r ≫ p) q j (𝟙 _) θ g
  have hw₁ : coherentRelativeConeBase r (𝟙 _) ≫ w = k ≫ coherentRelativeConeBase (r ≫ t) θ :=
    originalBaseChangeConeMap_base r t k (𝟙 _) θ e
  have hs₁ : coherentRelativeConeBase ((r ≫ p) ≫ q) θ ≫ s = coherentRelativeConeBase (r ≫ t) θ :=
    coherentRelativeConeMap_base _ _ _
  apply pushout.hom_ext
  · change coneFree r (𝟙 _) ≫ u ≫ v ≫ s = coneFree r (𝟙 _) ≫ w
    rw [← Category.assoc (coneFree r (𝟙 _)), hu₀, ← Category.assoc (coneFree (r ≫ p) (𝟙 _)),
      hv₀, hs₀, hw₀]
  · change coherentRelativeConeBase r (𝟙 _) ≫ u ≫ v ≫ s = coherentRelativeConeBase r (𝟙 _) ≫ w
    rw [← Category.assoc (coherentRelativeConeBase r (𝟙 _)), hu₁, Category.assoc i,
      ← Category.assoc (coherentRelativeConeBase (r ≫ p) (𝟙 _)), hv₁, Category.assoc j,
      hs₁, hw₁, ← Category.assoc i, realizedCollapse_comp p]

end
end HigherToposTheory
