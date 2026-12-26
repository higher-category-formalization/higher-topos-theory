module

public import HigherToposTheory.Chapter7.VerdierMarkedSource
public import HigherToposTheory.Foundations.SimplicialHomotopyInvariance
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsPointedSpheres
import all HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
import all HigherToposTheory.Chapter7.RelativeNerveMappingSections
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion

/-!
# The original sphere coordinates for the Verdier comparison

A pointed map of the quotient sphere is a simplex with the prescribed
constant boundary. Both cylinder formulas use the original parameters.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace HigherToposTheory.VerdierClasses

open SimplicialHomotopyGroup

universe u

noncomputable section

abbrev sphereIn (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ QuotientSphere.{u} n :=
  pushout.inl _ _

private theorem spherePushout (n : ℕ) :
    IsPushout (boundary.{u} n).ι (stdSimplex.isTerminalObj₀.from _)
      (sphereIn n) (quotientSpherePoint n) :=
  IsPushout.of_hasPushout (boundary.{u} n).ι (stdSimplex.isTerminalObj₀.from _)

private def basedDesc {Y : SSet.{u}} {p : Y _⦋0⦌} (L : SSet.{u} ⥤ SSet.{u})
    [PreservesColimitsOfShape WalkingSpan L] (n : ℕ) :
    {f : L.obj (QuotientSphere n) ⟶ Y // L.map (quotientSpherePoint n) ≫ f = SSet.const p} ≃
    {f : L.obj (Δ[n]) ⟶ Y // L.map (boundary n).ι ≫ f = SSet.const p} where
  toFun f := ⟨L.map (sphereIn n) ≫ f.val, by
    rw [← Category.assoc, ← L.map_comp, (spherePushout n).w, L.map_comp, Category.assoc,
      f.property, SSet.comp_const]⟩
  invFun g :=
    let po := (spherePushout n).map L
    ⟨po.desc g.val (SSet.const p) (g.property.trans (SSet.comp_const _ _).symm),
      po.inr_desc ..⟩
  left_inv f := by
    apply Subtype.ext
    apply ((spherePushout n).map L).hom_ext
    · exact ((spherePushout n).map L).inl_desc ..
    · exact (((spherePushout n).map L).inr_desc ..).trans f.property.symm
  right_inv g := Subtype.ext (((spherePushout n).map L).inl_desc ..)

variable {C : Type u} [Category.{u} C] {G A V : Cᵒᵖ ⥤ SSet.{u}} {n : ℕ}

/-- The literal point in the coefficient mapping space. -/
abbrev literalPoint (q : A ⟶ V) (v : V ⟶ G) :=
  simplicialPresheafMappingVertexEquiv A G (q ≫ v)

abbrev transposeAt (P : Cᵒᵖ ⥤ SSet.{u}) (K : SSet.{u}) :=
  (simplicialPresheafMappingHomEquiv P G K).symm

private theorem transposeAt_parameter {P : Cᵒᵖ ⥤ SSet.{u}} {K L : SSet.{u}}
    (f : K ⟶ L) (z : presheafTensor P L ⟶ G) :
    transposeAt P K (presheafTensorMapRight P f ≫ z) = f ≫ transposeAt P L z := by
  apply (transposeAt P K).symm.injective
  simp only [transposeAt, Equiv.symm_symm, Equiv.apply_symm_apply,
    simplicialPresheafMappingHomEquiv_parameter]

private theorem transposeAt_point (P : Cᵒᵖ ⥤ SSet.{u}) (K : SSet.{u}) (v : P ⟶ G) :
    transposeAt P K (presheafTensorFst P K ≫ v) =
      SSet.const (simplicialPresheafMappingVertexEquiv P G v) := by
  let t := stdSimplex.isTerminalObj₀.{u}.from K
  have ht : (SSet.const (simplicialPresheafMappingVertexEquiv P G v) :
      K ⟶ simplicialPresheafMappingSpace P G) =
      t ≫ SSet.yonedaEquiv.symm (simplicialPresheafMappingVertexEquiv P G v) := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have h₀ : transposeAt P Δ[0] (presheafTensorFst P Δ[0] ≫ v) =
      SSet.yonedaEquiv.symm (simplicialPresheafMappingVertexEquiv P G v) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change presheafTensorMapRight P (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 Δ[0]))) ≫
      presheafTensorFst P Δ[0] ≫ v = _
    rw [Equiv.symm_apply_apply]
    apply NatTrans.ext
    funext c
    ext m z
    rfl
  rw [ht, ← h₀, ← transposeAt_parameter]
  congr 1

private def basedCoefficients (q : A ⟶ V) (v : V ⟶ G)
    (T : SSet.{u}) :
    {f : presheafTensor A (QuotientSphere n ⊗ T) ⟶ G //
      presheafTensorMapRight A (quotientSpherePoint n ▷ T) ≫ f =
        presheafTensorFst _ _ ≫ q ≫ v} ≃
    {f : QuotientSphere n ⊗ T ⟶ simplicialPresheafMappingSpace A G //
      (quotientSpherePoint n ▷ T) ≫ f = SSet.const (literalPoint q v)} :=
  (transposeAt _ _).subtypeEquiv (fun f => by
    rw [← transposeAt_parameter, ← transposeAt_point]
    exact (transposeAt _ _).injective.eq_iff.symm)

private theorem const_point_ι (K : SSet.{u}) {Y : SSet.{u}} (p : Y _⦋0⦌) :
    (SSet.const ⟨p, Subcomplex.mem_ofSimplex_obj p⟩ : K ⟶ Subcomplex.ofSimplex p) ≫
      (Subcomplex.ofSimplex p).ι = SSet.const p := by simp

private def sphereRepresentative (q : A ⟶ V) (v : V ⟶ G) :
    SphereMaps n q v ≃ (simplicialPresheafMappingSpace A G).PtSimplex n
      (literalPoint q v) :=
  let e : SphereMaps n q v ≃
      {f : QuotientSphere n ⟶ simplicialPresheafMappingSpace A G //
        quotientSpherePoint n ≫ f = SSet.const (literalPoint q v)} :=
    (transposeAt _ _).subtypeEquiv (fun f => by
      rw [← transposeAt_parameter, ← transposeAt_point]
      exact (transposeAt _ _).injective.eq_iff.symm)
  (e.trans (basedDesc (𝟭 _) n)).trans {
    toFun := fun g => ⟨g.val, g.property.trans (const_point_ι _ _).symm⟩
    invFun := fun g => ⟨g.map, g.comm.trans (const_point_ι _ _)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private theorem sphereRepresentative_map (q : A ⟶ V) (v : V ⟶ G)
    (f : SphereMaps n q v) :
    (sphereRepresentative q v f).map = sphereIn n ≫ transposeAt _ _ f.val := rfl

private theorem sphereCylinderPoint (q : A ⟶ V) (v : V ⟶ G) (T : SSet.{u}) :
    presheafTensorMapRight A (fst Δ[0] T) ≫ pulledPoint q v =
      presheafTensorFst A (Δ[0] ⊗ T) ≫ q ≫ v := rfl

private theorem sphereRel_iff_relativeHomotopy {q : A ⟶ V} {v : V ⟶ G}
    (f g : SphereMaps n q v) :
    SphereRel f g ↔ Nonempty (RelativeMorphism.Homotopy
      (sphereRepresentative q v f) (sphereRepresentative q v g)) := by
  let L := tensorRight (Δ[1] : SSet.{u})
  let P := A
  let E := (basedCoefficients (n := n) q v Δ[1]).trans (basedDesc L n)
  have e_map (H : _) : (E H).val = (sphereIn n ▷ Δ[1]) ≫ transposeAt P _ H.val := rfl
  have face (i : Fin 2) (t : SphereMaps n q v) (H : _) :
      (if i = 0 then SSet.ι₀ else SSet.ι₁) ≫ (E H).val = (sphereRepresentative q v t).map ↔
        presheafTensorMapRight P (if i = 0 then SSet.ι₀ else SSet.ι₁) ≫ H.val = t.val := by
    let e : QuotientSphere n ⟶ QuotientSphere n ⊗ Δ[1] :=
      if i = 0 then SSet.ι₀ else SSet.ι₁
    let e' : (Δ[n] : SSet.{u}) ⟶ Δ[n] ⊗ Δ[1] :=
      if i = 0 then SSet.ι₀ else SSet.ι₁
    have swap : e' ≫ (sphereIn n ▷ Δ[1]) = sphereIn n ≫ e := by
      fin_cases i <;> rfl
    rw [e_map, sphereRepresentative_map, ← Category.assoc]
    change (e' ≫ (sphereIn n ▷ Δ[1])) ≫ _ = _ ↔ _
    rw [swap, Category.assoc, ← transposeAt_parameter]
    constructor
    · intro h
      apply (transposeAt P _).injective
      apply (spherePushout n).hom_ext h
      rw [transposeAt_parameter]
      change _ ≫ e ≫ _ = _
      have hswap : quotientSpherePoint n ≫ e =
          (if i = 0 then SSet.ι₀ else SSet.ι₁) ≫ (quotientSpherePoint n ▷ Δ[1]) := by
        fin_cases i <;> rfl
      rw [← Category.assoc, hswap, Category.assoc]
      change _ ≫ (quotientSpherePoint n ▷ Δ[1]) ≫
        (basedCoefficients q v Δ[1] H).val = _
      rw [(basedCoefficients q v Δ[1] H).property, SSet.comp_const,
        ← transposeAt_parameter, t.property, pulledPoint, transposeAt_point]
    · intro h
      rw [h]
  constructor
  · rintro ⟨H, h₀, h₁, hp⟩
    let h : {f : presheafTensor P (QuotientSphere n ⊗ Δ[1]) ⟶ G //
        presheafTensorMapRight P (quotientSpherePoint n ▷ Δ[1]) ≫ f =
          presheafTensorFst P (Δ[0] ⊗ Δ[1]) ≫ q ≫ v} :=
      ⟨H, hp.trans (sphereCylinderPoint q v Δ[1])⟩
    refine ⟨⟨(E h).val, (face 0 f h).2 h₀, (face 1 g h).2 h₁, ?_⟩⟩
    change L.map (boundary n).ι ≫ (E h).val = _
    rw [(E h).property, const_point_ι, SSet.comp_const]
  · rintro ⟨H⟩
    let h := E.symm ⟨H.h, H.rel.trans (by
      rw [const_point_ι, SSet.comp_const])⟩
    have hh : (E h).val = H.h := congrArg Subtype.val (E.apply_symm_apply _)
    refine ⟨h.val, (face 0 f h).1 (by rw [hh]; exact H.h₀),
      (face 1 g h).1 (by rw [hh]; exact H.h₁),
      h.property.trans (sphereCylinderPoint q v Δ[1]).symm⟩

/-- The strict relative quotient at a literal mark is the original mapping
space's homotopy group at the literal composite. -/
def sphereClassesEquivHomotopyGroup (q : A ⟶ V) (v : V ⟶ G)
    [(simplicialPresheafMappingSpace A G).KanComplex] :
    SphereClasses n q v ≃ SimplicialHomotopyGroup (simplicialPresheafMappingSpace A G)
      n (literalPoint q v) where
  toFun := Quot.lift (fun f => SimplicialHomotopyGroup.mk (sphereRepresentative q v f))
    (fun f g h => mk_eq_mk_of_homotopy ((sphereRel_iff_relativeHomotopy f g).1 h).some)
  invFun := Quot.lift (fun p => Quot.mk _ ((sphereRepresentative q v).symm p)) (by
    rintro p t ⟨h⟩
    symm
    apply Quot.sound
    apply (sphereRel_iff_relativeHomotopy _ _).2
    simpa only [Equiv.apply_symm_apply] using
      (show Nonempty (RelativeMorphism.Homotopy t p) from nonempty_homotopy_of_relStruct h))
  left_inv z := by
    obtain ⟨f, rfl⟩ := Quot.mk_surjective z
    exact congrArg (Quot.mk _) (Equiv.symm_apply_apply _ _)
  right_inv z := by
    obtain ⟨f, rfl⟩ := SimplicialHomotopyGroup.mk_surjective z
    exact congrArg SimplicialHomotopyGroup.mk (Equiv.apply_symm_apply _ _)

private def zeroRelStructOfEdge {Y : SSet.{u}} (p : Y _⦋0⦌)
    {x y : Y _⦋0⦌} (e : Y.Edge x y) :
    ((PtSimplex.equiv₀ p).symm y).RelStruct ((PtSimplex.equiv₀ p).symm x) 0 := by
  refine ⟨SSet.yonedaEquiv.symm e.edge, e.δ_zero_yonedaEquiv_symm,
    e.δ_one_yonedaEquiv_symm, ?_, ?_⟩
  · intro j hj
    have hj' : j < (0 : Fin 2) := hj
    exact (Fin.not_lt_zero j hj').elim
  · intro j hj
    have hj' : Fin.last 1 < j := hj
    exact ((Fin.le_last j).not_gt hj').elim

private def zeroGroupEquivComponents {Y : SSet.{u}} (p : Y _⦋0⦌) :
    SimplicialHomotopyGroup Y 0 p ≃ π₀ Y where
  toFun := Quot.lift (fun f => π₀.mk (PtSimplex.equiv₀ p f)) (by
    rintro f g ⟨h⟩
    symm
    apply π₀.sound
    refine Edge.mk (SSet.yonedaEquiv h.map) ?_ ?_
    · change _ = SSet.yonedaEquiv g.map
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← h.δ_succ_map]
      rfl
    · change _ = SSet.yonedaEquiv f.map
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← h.δ_castSucc_map]
      rfl)
  invFun := π₀.lift (fun z => SimplicialHomotopyGroup.mk ((PtSimplex.equiv₀ p).symm z)) (by
    intro a b e
    symm
    apply Quot.sound
    exact ⟨zeroRelStructOfEdge p e⟩)
  left_inv z := by
    obtain ⟨f, rfl⟩ := SimplicialHomotopyGroup.mk_surjective z
    exact congrArg SimplicialHomotopyGroup.mk ((PtSimplex.equiv₀ p).symm_apply_apply f)
  right_inv z := by
    obtain ⟨y, rfl⟩ := π₀.mk_surjective z
    exact congrArg π₀.mk ((PtSimplex.equiv₀ p).apply_symm_apply y)

/-- In degree zero the free vertex identifies the strict classes with components. -/
def sphereZeroClassesEquiv (q : A ⟶ V) (v : V ⟶ G)
    [(simplicialPresheafMappingSpace A G).KanComplex] :
    SphereClasses 0 q v ≃ π₀ (simplicialPresheafMappingSpace A G) :=
  (sphereClassesEquivHomotopyGroup q v).trans (zeroGroupEquivComponents (literalPoint q v))

/-- On representatives the degree-zero comparison reads the free vertex. -/
theorem sphereZeroClassesEquiv_mk (q : A ⟶ V) (v : V ⟶ G)
    [(simplicialPresheafMappingSpace A G).KanComplex] (x : SphereMaps 0 q v) :
    sphereZeroClassesEquiv q v (Quot.mk _ x) =
      π₀.mk (SSet.yonedaEquiv (sphereIn 0 ≫ transposeAt A _ x.val)) := by rfl

/-- The free vertex of the constant sphere is the original prescribed point. -/
theorem sphereZeroClassesEquiv_constant (q : A ⟶ V) (v : V ⟶ G)
    [(simplicialPresheafMappingSpace A G).KanComplex] :
    sphereZeroClassesEquiv q v (Quot.mk _ (constantSphere 0 q v)) = π₀.mk (literalPoint q v) := by
  rw [sphereZeroClassesEquiv_mk]
  change π₀.mk (SSet.yonedaEquiv (sphereIn 0 ≫ transposeAt A _
    (presheafTensorFst A (QuotientSphere 0) ≫ (q ≫ v)))) = _
  rw [transposeAt_point, SSet.comp_const, SSet.yonedaEquiv_const]

private theorem edge_of_component_eq {Y : SSet.{u}} [Y.KanComplex] {x y : Y _⦋0⦌}
    (h : π₀.mk x = π₀.mk y) : Nonempty (SSet.Edge x y) := by
  let := homotopyCategory_isGroupoid_of_kanComplex (X := Y)
  have hIso : Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) := by
    rw [π₀.mk_eq_mk_iff] at h
    induction h with
    | rel a b h => exact h.map (fun e => asIso (SSet.HomotopyCategory.homMk e))
    | refl a => exact ⟨Iso.refl _⟩
    | symm a b _ h => exact h.map Iso.symm
    | trans a b c _ _ h₁ h₂ => exact ⟨h₁.some ≪≫ h₂.some⟩
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom hIso.some.hom
  exact ⟨e⟩

/-- In a Kan coefficient mapping space, equality of the literal relative classes
admits a single homotopy with the same original fixed side. -/
theorem sphereRel_of_class_eq {q : A ⟶ V} {v : V ⟶ G}
    [(simplicialPresheafMappingSpace A G).KanComplex]
    {f g : SphereMaps n q v} (h : Quot.mk SphereRel f = Quot.mk SphereRel g) : SphereRel f g := by
  apply (sphereRel_iff_relativeHomotopy f g).2
  cases n with
  | zero =>
      have he := congrArg (sphereZeroClassesEquiv q v) h
      obtain ⟨e⟩ := edge_of_component_eq he
      apply nonempty_homotopy_of_relStruct
      simpa only [Equiv.symm_apply_apply, show Fin.last 0 = (0 : Fin 1) by apply Fin.ext; rfl]
        using zeroRelStructOfEdge (literalPoint q v) e
  | succ n =>
      have h' : SimplicialHomotopyGroup.mk (sphereRepresentative q v f) =
          SimplicialHomotopyGroup.mk (sphereRepresentative q v g) :=
        congrArg (sphereClassesEquivHomotopyGroup q v) h
      obtain ⟨e⟩ := (nonempty_relStruct_last_iff _ _).2 ((mk_eq_mk_iff _ _).1 h'.symm)
      exact nonempty_homotopy_of_relStruct e

end

end HigherToposTheory.VerdierClasses
