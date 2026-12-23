module

public import HigherToposTheory.Chapter3.CoherentStraighteningOriginalTargetUnitCoherence
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalTargetUnitCoherence
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalConeCoherence
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningSourceChange
import all Mathlib.CategoryTheory.Limits.HasLimits

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {X U T S : SSet.{u}} {B D E : SmallSimplicialCategory.{u}}

private theorem coherentRelativeConeSourceChange_inv_inl (r : X ⟶ T) (p : T ⟶ S)
    (ψ : coherentRealization.obj S ⟶ D) :
    coneFree r (coherentRealization.map p ≫ ψ) ≫ (coherentRelativeConeSourceChange p ψ r).inv =
      coneFree (r ≫ p) ψ := by
  let e := coherentRelativeConeSourceChange p ψ r
  have h : coneFree (r ≫ p) ψ ≫ e.hom = coneFree r (coherentRealization.map p ≫ ψ) :=
    coherentRelativeConeSourceChange_inl p ψ r
  rw [← h, Category.assoc, e.hom_inv_id]
  exact Category.comp_id _

private theorem coherentRelativeConeSourceChange_inv_base (r : X ⟶ T) (p : T ⟶ S)
    (ψ : coherentRealization.obj S ⟶ D) :
    coherentRelativeConeBase r (coherentRealization.map p ≫ ψ) ≫ (coherentRelativeConeSourceChange p ψ r).inv =
      coherentRelativeConeBase (r ≫ p) ψ := by
  let e := coherentRelativeConeSourceChange p ψ r
  have h : coherentRelativeConeBase (r ≫ p) ψ ≫ e.hom =
      coherentRelativeConeBase r (coherentRealization.map p ≫ ψ) :=
    coherentRelativeConeSourceChange_base p ψ r
  rw [← h, Category.assoc, e.hom_inv_id, Category.comp_id]

variable (r : X ⟶ T) (p : T ⟶ S) (i : B ⟶ D)
  (φ : coherentRealization.obj T ⟶ B) (ψ : coherentRealization.obj S ⟶ D)
  (h : coherentRealization.map p ≫ ψ = φ ≫ i)

private def originalBaseChangeConeMap : coherentRelativeCone r φ ⟶ coherentRelativeCone (r ≫ p) ψ :=
  coneTargetMap φ i r ≫ transportConeLabel r h.symm ≫ (coherentRelativeConeSourceChange p ψ r).inv

private theorem originalBaseChangeConeMap_inl :
    coneFree r φ ≫ originalBaseChangeConeMap r p i φ ψ h = coneFree (r ≫ p) ψ := by
  let t := transportConeLabel r h.symm
  have ht : coneFree r (φ ≫ i) ≫ t = coneFree r (coherentRealization.map p ≫ ψ) :=
    coneFree_labelTransport r h.symm
  change coneFree r φ ≫ coneTargetMap φ i r ≫ t ≫ (coherentRelativeConeSourceChange p ψ r).inv = _
  rw [← Category.assoc (coneFree r φ), coneTargetMap_free,
    ← Category.assoc (coneFree r (φ ≫ i)), ht, coherentRelativeConeSourceChange_inv_inl]

private theorem originalBaseChangeConeMap_base :
    coherentRelativeConeBase r φ ≫ originalBaseChangeConeMap r p i φ ψ h =
      i ≫ coherentRelativeConeBase (r ≫ p) ψ := by
  let t := transportConeLabel r h.symm
  have ht : coherentRelativeConeBase r (φ ≫ i) ≫ t =
      coherentRelativeConeBase r (coherentRealization.map p ≫ ψ) :=
    coneBase_labelTransport r h.symm
  change coherentRelativeConeBase r φ ≫ coneTargetMap φ i r ≫ t ≫ (coherentRelativeConeSourceChange p ψ r).inv = _
  rw [← Category.assoc (coherentRelativeConeBase r φ), coneTargetMap_base, Category.assoc i,
    ← Category.assoc (coherentRelativeConeBase r (φ ≫ i)), ht, coherentRelativeConeSourceChange_inv_base]

/-- The original base-change cone preserves the original apex. -/
private theorem originalBaseChangeConeMap_apex :
    (originalBaseChangeConeMap r p i φ ψ h).obj (coherentRelativeConeApex r φ) =
      coherentRelativeConeApex (r ≫ p) ψ :=
  congrArg (fun f ↦ f.obj (coherentConeVertex X)) (originalBaseChangeConeMap_inl r p i φ ψ h)

private theorem originalBaseChangeConeMap_old (x : B) :
    (originalBaseChangeConeMap r p i φ ψ h).obj ((coherentRelativeConeBase r φ).obj x) =
      (coherentRelativeConeBase (r ≫ p) ψ).obj (i.obj x) :=
  congrArg (fun f ↦ f.obj x) (originalBaseChangeConeMap_base r p i φ ψ h)

include h in
private theorem originalBaseChangeConeMap_comp_label
    (q : S ⟶ U) (j : D ⟶ E) (θ : coherentRealization.obj U ⟶ E)
    (g : coherentRealization.map q ≫ θ = ψ ≫ j) :
    coherentRealization.map (p ≫ q) ≫ θ = φ ≫ (i ≫ j) := by
  rw [coherentRealization.map_comp, Category.assoc, g, ← Category.assoc (coherentRealization.map p), h,
    Category.assoc]

/-- The actual base-change cone maps compose with the original source
and label maps. The result on the total cone has its original apex. -/
private theorem originalBaseChangeConeMap_comp
    (q : S ⟶ U) (j : D ⟶ E) (θ : coherentRealization.obj U ⟶ E)
    (g : coherentRealization.map q ≫ θ = ψ ≫ j) :
    originalBaseChangeConeMap r p i φ ψ h ≫ originalBaseChangeConeMap (r ≫ p) q j ψ θ g ≫
        eqToHom (congrArg (fun f ↦ coherentRelativeCone f θ) (Category.assoc r p q)) =
      originalBaseChangeConeMap r (p ≫ q) (i ≫ j) φ θ (originalBaseChangeConeMap_comp_label p i φ ψ h q j θ g) := by
  let e := Category.assoc r p q
  let t := eqToHom (congrArg (fun f ↦ coherentRelativeCone f θ) e)
  let u := originalBaseChangeConeMap r p i φ ψ h
  let v := originalBaseChangeConeMap (r ≫ p) q j ψ θ g
  let w := originalBaseChangeConeMap r (p ≫ q) (i ≫ j) φ θ
    (originalBaseChangeConeMap_comp_label p i φ ψ h q j θ g)
  have hfree : coneFree ((r ≫ p) ≫ q) θ ≫ t = coneFree (r ≫ p ≫ q) θ := by
    let H (a b : X ⟶ U) (e : a = b) :
        coneFree a θ ≫ eqToHom (congrArg (fun f ↦ coherentRelativeCone f θ) e) = coneFree b θ := by
      cases e
      simp
    exact H _ _ e
  have hbase : coherentRelativeConeBase ((r ≫ p) ≫ q) θ ≫ t =
      coherentRelativeConeBase (r ≫ p ≫ q) θ := by
    let H (a b : X ⟶ U) (e : a = b) :
        coherentRelativeConeBase a θ ≫ eqToHom (congrArg (fun f ↦ coherentRelativeCone f θ) e) =
          coherentRelativeConeBase b θ := by
      cases e
      simp
    exact H _ _ e
  apply pushout.hom_ext
  · change coneFree r φ ≫ (u ≫ v ≫ t) = coneFree r φ ≫ w
    calc
      _ = coneFree (r ≫ p) ψ ≫ v ≫ t := by rw [← Category.assoc (coneFree r φ),
        show coneFree r φ ≫ u = coneFree (r ≫ p) ψ from originalBaseChangeConeMap_inl r p i φ ψ h]
      _ = coneFree ((r ≫ p) ≫ q) θ ≫ t := by rw [← Category.assoc (coneFree (r ≫ p) ψ),
        show coneFree (r ≫ p) ψ ≫ v = coneFree ((r ≫ p) ≫ q) θ from
          originalBaseChangeConeMap_inl (r ≫ p) q j ψ θ g]
      _ = coneFree (r ≫ p ≫ q) θ := hfree
      _ = _ := (originalBaseChangeConeMap_inl r (p ≫ q) (i ≫ j) φ θ _).symm
  · change coherentRelativeConeBase r φ ≫ (u ≫ v ≫ t) = coherentRelativeConeBase r φ ≫ w
    calc
      _ = i ≫ (coherentRelativeConeBase (r ≫ p) ψ ≫ v ≫ t) := by
        rw [← Category.assoc (coherentRelativeConeBase r φ),
          show coherentRelativeConeBase r φ ≫ u = i ≫ coherentRelativeConeBase (r ≫ p) ψ from
            originalBaseChangeConeMap_base r p i φ ψ h, Category.assoc i]
      _ = i ≫ j ≫ coherentRelativeConeBase ((r ≫ p) ≫ q) θ ≫ t := by
        rw [← Category.assoc (coherentRelativeConeBase (r ≫ p) ψ),
          show coherentRelativeConeBase (r ≫ p) ψ ≫ v = j ≫ coherentRelativeConeBase ((r ≫ p) ≫ q) θ from
            originalBaseChangeConeMap_base (r ≫ p) q j ψ θ g, Category.assoc j]
      _ = (i ≫ j) ≫ coherentRelativeConeBase (r ≫ p ≫ q) θ := by rw [hbase, Category.assoc]
      _ = _ := (originalBaseChangeConeMap_base r (p ≫ q) (i ≫ j) φ θ _).symm

end
end HigherToposTheory
