module

public import HigherToposTheory.Chapter5.CubeSimplexOrientation
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# A relator as a strict cubical disk

The boundary is traversed from the lower-left corner, along the bottom from left to right,
then up the right edge, left along the top and down the left edge.
-/

public section

open CategoryTheory Set
open scoped Topology unitInterval

universe u

namespace HigherToposTheory.WallRelatorDisk

noncomputable section

private def boundaryPoint (s t : I) (h : s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) :
    ULift.{u} (Cube.boundary (Fin 2)) := by
  refine ⟨⟨![s, t], ?_⟩⟩
  rcases h with h | h | h | h
  · exact ⟨0, Or.inl h⟩
  · exact ⟨0, Or.inr h⟩
  · exact ⟨1, Or.inl h⟩
  · exact ⟨1, Or.inr h⟩

/-- The lower-left corner of the lifted square boundary. -/
def cubeBasepoint : ULift.{u} (Cube.boundary (Fin 2)) :=
  boundaryPoint 0 0 (Or.inl rfl)

private def bottom : Path (cubeBasepoint.{u}) (boundaryPoint 1 0 (Or.inr (Or.inl rfl))) where
  toFun s := boundaryPoint s 0 (Or.inr (Or.inr (Or.inl rfl)))
  continuous_toFun := by
    refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
    refine continuous_pi ?_
    rw [Fin.forall_fin_two]
    exact ⟨continuous_id, continuous_const⟩
  source' := rfl
  target' := rfl

private def right : Path (boundaryPoint 1 0 (Or.inr (Or.inl rfl)))
    (boundaryPoint 1 1 (Or.inr (Or.inl rfl))) where
  toFun t := boundaryPoint 1 t (Or.inr (Or.inl rfl))
  continuous_toFun := by
    refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
    refine continuous_pi ?_
    rw [Fin.forall_fin_two]
    exact ⟨continuous_const, continuous_id⟩
  source' := rfl
  target' := rfl

private def top : Path (boundaryPoint 0 1 (Or.inl rfl)) (boundaryPoint 1 1 (Or.inr (Or.inl rfl))) where
  toFun s := boundaryPoint s 1 (Or.inr (Or.inr (Or.inr rfl)))
  continuous_toFun := by
    refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
    refine continuous_pi ?_
    rw [Fin.forall_fin_two]
    exact ⟨continuous_id, continuous_const⟩
  source' := rfl
  target' := rfl

private def left : Path (cubeBasepoint.{u}) (boundaryPoint 0 1 (Or.inl rfl)) where
  toFun t := boundaryPoint 0 t (Or.inl rfl)
  continuous_toFun := by
    refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
    refine continuous_pi ?_
    rw [Fin.forall_fin_two]
    exact ⟨continuous_const, continuous_id⟩
  source' := rfl
  target' := rfl

/-- The positive coordinate traversal of the full square boundary. -/
def cubeBoundaryLoop : Path (cubeBasepoint.{u}) cubeBasepoint :=
  ((bottom.trans right).trans top.symm).trans left.symm

private def attachingMap {A : TopCat.{u}} {a : A} (p : Path a a) :
    C(ULift.{u} (Cube.boundary (Fin 2)), A) := by
  classical
  let bottomFace : Set (ULift.{u} (Cube.boundary (Fin 2))) := {z | z.down.val 1 = 0}
  let otherFaces : Set (ULift.{u} (Cube.boundary (Fin 2))) :=
    {z | z.down.val 1 = 1} ∪ ({z | z.down.val 0 = 0} ∪ {z | z.down.val 0 = 1})
  have coord (i : Fin 2) :
      Continuous (fun z : ULift.{u} (Cube.boundary (Fin 2)) ↦ z.down.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_uliftDown)
  let b := bottomFace.piecewise (fun z ↦ p (z.down.val 0)) (fun _ ↦ a)
  have hb : ContinuousOn b bottomFace := by
    refine ((map_continuous p).comp (coord 0)).continuousOn.congr ?_
    exact fun z hz ↦ piecewise_eq_of_mem _ _ _ hz
  have hother : ∀ z ∈ otherFaces, b z = a := by
    intro z hz
    change bottomFace.piecewise (fun z ↦ p (z.down.val 0)) (fun _ ↦ a) z = a
    by_cases h0 : z ∈ bottomFace
    · rw [piecewise_eq_of_mem _ _ _ h0]
      rcases hz with h1 | h0' | h1'
      · exact (zero_ne_one ((show z.down.val 1 = 0 from h0).symm.trans h1)).elim
      · rw [show z.down.val 0 = 0 from h0', p.source]
      · rw [show z.down.val 0 = 1 from h1', p.target]
    · exact piecewise_eq_of_notMem _ _ _ h0
  have hcover : bottomFace ∪ otherFaces = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨i, hi⟩ := z.down.property
    fin_cases i
    · exact Or.inr (Or.inr hi)
    · exact hi.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
  refine ⟨b, continuousOn_univ.mp ?_⟩
  rw [← hcover]
  exact hb.union_of_isClosed (continuousOn_const.congr hother)
    (isClosed_eq (coord 1) continuous_const)
    ((isClosed_eq (coord 1) continuous_const).union
      ((isClosed_eq (coord 0) continuous_const).union (isClosed_eq (coord 0) continuous_const)))

private theorem attachingMap_apply {A : TopCat.{u}} {a : A} (p : Path a a)
    (z : ULift.{u} (Cube.boundary (Fin 2))) :
    attachingMap p z = if z.down.val 1 = 0 then p (z.down.val 0) else a := by
  classical
  rfl

private theorem attachingMap_basepoint {A : TopCat.{u}} {a : A} (p : Path a a) :
    attachingMap p cubeBasepoint = a := by
  rw [attachingMap_apply]
  exact (ite_eq_left rfl).trans p.source

/-- A based nullhomotopy of the mapped loop gives a strict square over the target map. -/
def cubeOfNullhomotopy {A X : TopCat.{u}} (f : A ⟶ X) {a : A} (p : Path a a)
    (H : (p.map f.hom.continuous).Homotopy (Path.refl (f a))) :
    CubeSimplexOrientation.cubePair.{u} 2 ⟶ Arrow.mk f := by
  let d : C(ULift.{u} (I^(Fin 2)), X) :=
    ⟨fun z ↦ H (z.down 1, z.down 0), H.continuous.comp
      (((continuous_apply 1).comp continuous_uliftDown).prodMk
        ((continuous_apply 0).comp continuous_uliftDown))⟩
  refine Arrow.homMk (TopCat.ofHom (attachingMap p)) (TopCat.ofHom d) ?_
  apply ConcreteCategory.hom_ext
  intro z
  change f (attachingMap p z) = H (z.down.val 1, z.down.val 0)
  rw [attachingMap_apply]
  split_ifs with h
  · rw [h, H.apply_zero]
    rfl
  · obtain ⟨i, hi⟩ := z.down.property
    fin_cases i
    · rcases hi with h0 | h1
      · rw [show z.down.val 0 = 0 from h0, H.source]
      · rw [show z.down.val 0 = 1 from h1, H.target]
    · rcases hi with h0 | h1
      · exact (h h0).elim
      · rw [show z.down.val 1 = 1 from h1, H.apply_one]
        rfl

/-- The attaching boundary sends the distinguished corner to the original basepoint. -/
theorem cubeOfNullhomotopy_basepoint {A X : TopCat.{u}} (f : A ⟶ X) {a : A}
    (p : Path a a) (H : (p.map f.hom.continuous).Homotopy (Path.refl (f a))) :
    (cubeOfNullhomotopy f p H).left cubeBasepoint = a :=
  attachingMap_basepoint p

/-- The bottom edge of the attaching map is the original path, with its original parameter. -/
theorem cubeOfNullhomotopy_bottom {A X : TopCat.{u}} (f : A ⟶ X) {a : A}
    (p : Path a a) (H : (p.map f.hom.continuous).Homotopy (Path.refl (f a))) (t : I) :
    (cubeOfNullhomotopy f p H).left (ULift.up ⟨![t, 0], ⟨1, Or.inl rfl⟩⟩) = p t := by
  change attachingMap p (bottom t) = p t
  rw [attachingMap_apply]
  exact ite_eq_left rfl

/-- Each of the other three faces of the attaching map is constant at the basepoint. -/
theorem cubeOfNullhomotopy_otherFaces {A X : TopCat.{u}} (f : A ⟶ X) {a : A}
    (p : Path a a) (H : (p.map f.hom.continuous).Homotopy (Path.refl (f a)))
    (z : ULift.{u} (Cube.boundary (Fin 2)))
    (hz : z.down.val 1 = 1 ∨ z.down.val 0 = 0 ∨ z.down.val 0 = 1) :
    (cubeOfNullhomotopy f p H).left z = a := by
  change attachingMap p z = a
  rw [attachingMap_apply]
  rcases hz with h | h | h
  · rw [h, ite_eq_right one_ne_zero]
  · rw [h, p.source, ite_self]
  · rw [h, p.target, ite_self]

/-- The full oriented boundary represents the actual loop (p), with the other edges
contributing constant paths. -/
theorem cubeOfNullhomotopy_boundary {A X : TopCat.{u}} (f : A ⟶ X) {a : A}
    (p : Path a a) (H : (p.map f.hom.continuous).Homotopy (Path.refl (f a))) :
    let q := cubeOfNullhomotopy f p H
    let h := cubeOfNullhomotopy_basepoint f p H
    Path.Homotopic.Quotient.mk ((cubeBoundaryLoop.map q.left.hom.continuous).cast h.symm h.symm) =
      Path.Homotopic.Quotient.mk p := by
  let g := attachingMap p
  have h₀₀ : g cubeBasepoint = a := attachingMap_basepoint p
  have h₁₀ : g (boundaryPoint 1 0 (Or.inr (Or.inl rfl))) = a := by
    rw [attachingMap_apply]
    exact (ite_eq_left rfl).trans p.target
  have h₁₁ : g (boundaryPoint 1 1 (Or.inr (Or.inl rfl))) = a := by
    rw [attachingMap_apply]
    exact ite_eq_right one_ne_zero
  have h₀₁ : g (boundaryPoint 0 1 (Or.inl rfl)) = a := by
    rw [attachingMap_apply]
    exact ite_eq_right one_ne_zero
  have hb : (bottom.map g.continuous).cast h₀₀.symm h₁₀.symm = p := by
    ext t
    exact cubeOfNullhomotopy_bottom f p H t
  have hr : (right.map g.continuous).cast h₁₀.symm h₁₁.symm = Path.refl a := by
    ext t
    exact cubeOfNullhomotopy_otherFaces f p H (right t) (Or.inr (Or.inr rfl))
  have ht : (top.symm.map g.continuous).cast h₁₁.symm h₀₁.symm = Path.refl a := by
    ext t
    exact cubeOfNullhomotopy_otherFaces f p H (top.symm t) (Or.inl rfl)
  have hl : (left.symm.map g.continuous).cast h₀₁.symm h₀₀.symm = Path.refl a := by
    ext t
    exact cubeOfNullhomotopy_otherFaces f p H (left.symm t) (Or.inr (Or.inl rfl))
  change Path.Homotopic.Quotient.mk ((cubeBoundaryLoop.map g.continuous).cast h₀₀.symm h₀₀.symm) =
    Path.Homotopic.Quotient.mk p
  rw [cubeBoundaryLoop, Path.map_trans _ _ g.continuous, Path.map_trans _ _ g.continuous,
    Path.map_trans _ _ g.continuous, Path.cast_trans _ _ h₀₀.symm h₀₁.symm h₀₀.symm,
    Path.cast_trans _ _ h₀₀.symm h₁₁.symm h₀₁.symm,
    Path.cast_trans _ _ h₀₀.symm h₁₀.symm h₁₁.symm, hb, hr, ht, hl]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_refl]

/-- The image of the lower-left corner under the Book's strict pair comparison. -/
def simplexBasepoint : SSet.toTop.obj (simplexDiskPair.{u} 2).left :=
  (CubeSimplexOrientation.cubeToSimplexPairIso 2).hom.left cubeBasepoint

/-- The positive square traversal in the realized simplex-boundary coordinates. -/
def simplexBoundaryLoop : Path (simplexBasepoint.{u}) simplexBasepoint :=
  cubeBoundaryLoop.map (CubeSimplexOrientation.cubeToSimplexPairIso 2).hom.left.hom.continuous

/-- Transport the strict square of the nullhomotopy into the actual realized simplex pair. -/
def ofNullhomotopy {A X : SSet.{u}} (f : A ⟶ X) {a : SSet.toTop.obj A} (p : Path a a)
    (H : (p.map (SSet.toTop.map f).hom.continuous).Homotopy
      (Path.refl (SSet.toTop.map f a))) :
    RealizedRelativeDisk (Arrow.mk (SSet.toTop.map f)) 2 :=
  (CubeSimplexOrientation.cubeToSimplexPairIso 2).inv ≫ cubeOfNullhomotopy (SSet.toTop.map f) p H

private theorem compareBoundary {A X : SSet.{u}} (f : A ⟶ X) {a : SSet.toTop.obj A}
    (p : Path a a) (H : (p.map (SSet.toTop.map f).hom.continuous).Homotopy
      (Path.refl (SSet.toTop.map f a))) :
    (CubeSimplexOrientation.cubeToSimplexPairIso 2).hom.left ≫ (ofNullhomotopy f p H).left =
      (cubeOfNullhomotopy (SSet.toTop.map f) p H).left := by
  let e := CubeSimplexOrientation.cubeToSimplexPairIso.{u} 2
  let c := cubeOfNullhomotopy (SSet.toTop.map f) p H
  have he : e.hom ≫ (e.inv ≫ c) = c := by rw [Iso.hom_inv_id_assoc]
  exact congrArg Arrow.Hom.left he

/-- The actual simplex attaching map takes its distinguished boundary point to the basepoint. -/
theorem ofNullhomotopy_basepoint {A X : SSet.{u}} (f : A ⟶ X) {a : SSet.toTop.obj A}
    (p : Path a a) (H : (p.map (SSet.toTop.map f).hom.continuous).Homotopy
      (Path.refl (SSet.toTop.map f a))) :
    (ofNullhomotopy f p H).left simplexBasepoint = a :=
  (ConcreteCategory.congr_hom (compareBoundary f p H) cubeBasepoint).trans
    (cubeOfNullhomotopy_basepoint (SSet.toTop.map f) p H)

/-- The attaching map on the transported bottom edge is literally the original loop. -/
theorem ofNullhomotopy_bottom {A X : SSet.{u}} (f : A ⟶ X) {a : SSet.toTop.obj A}
    (p : Path a a) (H : (p.map (SSet.toTop.map f).hom.continuous).Homotopy
      (Path.refl (SSet.toTop.map f a))) (t : I) :
    (ofNullhomotopy f p H).left
      ((CubeSimplexOrientation.cubeToSimplexPairIso 2).hom.left
        (ULift.up ⟨![t, 0], ⟨1, Or.inl rfl⟩⟩)) = p t :=
  (ConcreteCategory.congr_hom (compareBoundary f p H)
    (ULift.up ⟨![t, 0], ⟨1, Or.inl rfl⟩⟩)).trans
      (cubeOfNullhomotopy_bottom (SSet.toTop.map f) p H t)

/-- The other three edges, in the same strict simplex coordinates, are constant. -/
theorem ofNullhomotopy_otherFaces {A X : SSet.{u}} (f : A ⟶ X) {a : SSet.toTop.obj A}
    (p : Path a a) (H : (p.map (SSet.toTop.map f).hom.continuous).Homotopy
      (Path.refl (SSet.toTop.map f a))) (z : ULift.{u} (Cube.boundary (Fin 2)))
    (hz : z.down.val 1 = 1 ∨ z.down.val 0 = 0 ∨ z.down.val 0 = 1) :
    (ofNullhomotopy f p H).left
      ((CubeSimplexOrientation.cubeToSimplexPairIso 2).hom.left z) = a :=
  (ConcreteCategory.congr_hom (compareBoundary f p H) z).trans
    (cubeOfNullhomotopy_otherFaces (SSet.toTop.map f) p H z hz)

/-- The attaching map sends the full simplex boundary loop to the prescribed based loop class. -/
theorem ofNullhomotopy_boundary {A X : SSet.{u}} (f : A ⟶ X) {a : SSet.toTop.obj A}
    (p : Path a a) (H : (p.map (SSet.toTop.map f).hom.continuous).Homotopy
      (Path.refl (SSet.toTop.map f a))) :
    let q := ofNullhomotopy f p H
    let h := ofNullhomotopy_basepoint f p H
    FundamentalGroup.mapOfEq q.left.hom h
      (FundamentalGroup.fromPath (.mk simplexBoundaryLoop)) = FundamentalGroup.fromPath (.mk p) := by
  dsimp only
  rw [FundamentalGroup.mapOfEq_apply]
  let h := ofNullhomotopy_basepoint f p H
  let q := ofNullhomotopy f p H
  let c := cubeOfNullhomotopy (SSet.toTop.map f) p H
  let hc := cubeOfNullhomotopy_basepoint (SSet.toTop.map f) p H
  change FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((simplexBoundaryLoop.map q.left.hom.continuous).cast h.symm h.symm)) =
    FundamentalGroup.fromPath (.mk p)
  have hpath : (simplexBoundaryLoop.map q.left.hom.continuous).cast h.symm h.symm =
      (cubeBoundaryLoop.map c.left.hom.continuous).cast hc.symm hc.symm := by
    ext t
    exact ConcreteCategory.congr_hom (compareBoundary f p H) (cubeBoundaryLoop t)
  rw [hpath]
  exact congrArg FundamentalGroup.fromPath
    (cubeOfNullhomotopy_boundary (SSet.toTop.map f) p H)

/-- Choose a representative of the kernel element and an endpoint-fixed nullhomotopy of its
image. This form also gives access to the individual face equations of the disk. -/
theorem exists_nullhomotopy_of_fundamentalGroupMap_eq_one {A X : SSet.{u}} (f : A ⟶ X)
    (a : SSet.toTop.obj A) (r : FundamentalGroup (SSet.toTop.obj A) a)
    (hr : FundamentalGroup.map (SSet.toTop.map f).hom a r = 1) :
    ∃ p : Path a a, FundamentalGroup.fromPath (.mk p) = r ∧
      (p.map (SSet.toTop.map f).hom.continuous).Homotopic (Path.refl (SSet.toTop.map f a)) := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep r.toPath
  have hnull : Path.Homotopic.Quotient.mk (p.map (SSet.toTop.map f).hom.continuous) =
      Path.Homotopic.Quotient.mk (Path.refl (SSet.toTop.map f a)) := by
    change (Path.Homotopic.Quotient.mk p).map (SSet.toTop.map f).hom = _
    exact (congrArg (fun q : Path.Homotopic.Quotient a a ↦ q.map (SSet.toTop.map f).hom) hp).trans
      (congrArg FundamentalGroup.toPath hr)
  exact ⟨p, congrArg FundamentalGroup.fromPath hp, Path.Homotopic.Quotient.eq.mp hnull⟩

/-- Each element in the kernel of the actual based realization map is represented by the
attaching boundary of a realized 2-disk over that same map. -/
theorem exists_of_fundamentalGroupMap_eq_one {A X : SSet.{u}} (f : A ⟶ X)
    (a : SSet.toTop.obj A) (r : FundamentalGroup (SSet.toTop.obj A) a)
    (hr : FundamentalGroup.map (SSet.toTop.map f).hom a r = 1) :
    ∃ (q : RealizedRelativeDisk (Arrow.mk (SSet.toTop.map f)) 2)
      (h : q.left simplexBasepoint = a), FundamentalGroup.mapOfEq q.left.hom h
        (FundamentalGroup.fromPath (.mk simplexBoundaryLoop)) = r := by
  obtain ⟨p, hp, ⟨H⟩⟩ := exists_nullhomotopy_of_fundamentalGroupMap_eq_one f a r hr
  exact ⟨ofNullhomotopy f p H, ofNullhomotopy_basepoint f p H,
    (ofNullhomotopy_boundary f p H).trans hp⟩

end

end HigherToposTheory.WallRelatorDisk
