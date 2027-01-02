module

public import HigherToposTheory.Chapter4.CoherentNerveCompositionTriangles
import all HigherToposTheory.Chapter4.PointedYonedaTriangles
import all HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CylinderSpan
import HigherToposTheory.Chapter1.LocalizedKanMaps
-- The transport equation uses the underlying cylinder of simplicialHomotopyOfCylinder.
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import all HigherToposTheory.Chapter5.FullyFaithfulPresheafFunctors

/-!
# Parameterized transport in the mapping objects for space tensors

The original fixed-source arrow fibration transports families of arrows along
entire families of target arrows. In a coherent nerve the resulting
composition is the map on the two original enriched Hom objects.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section CylinderTransport

variable {B C : SSet.{u}} {x y z : C _⦋0⦌}
  (a : B ⟶ cylinderMappingFiber x y) (b : B ⟶ cylinderMappingFiber y z)

/-- A family of lifts of the actual second edge, with the literal family
of first arrows prescribed at the initial endpoint. -/
structure CylinderTargetLift where
  lift : B ⊗ Δ[1] ⟶ fixedSourceArrows x
  target : lift ≫ fixedSourceArrowsTarget x = cylinderFamilyPrism b
  source : SSet.ι₀ ≫ lift = a ≫ cylinderToFixedSource x y

namespace CylinderTargetLift

variable {a b}

/-- The image of the original terminal endpoint in the strict target
mapping object. -/
def result (l : CylinderTargetLift a b) : B ⟶ cylinderMappingFiber x z :=
  pullback.lift (SSet.ι₁ ≫ l.lift) (stdSimplex.isTerminalObj₀.from B) (by
    rw [Category.assoc, l.target, cylinderFamilyPrism_one, SSet.comp_const]) ≫
      (fixedSourceTargetFiberIso x z).hom

theorem result_fixedSource (l : CylinderTargetLift a b) :
    l.result ≫ cylinderToFixedSource x z = SSet.ι₁ ≫ l.lift := by
  rw [result, cylinderToFixedSource, Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_fst]

private theorem endpoint_comp (l : CylinderTargetLift a b)
    (q : pullback (SSet.ι₁ ≫ cylinderFamilyPrism b) (fixedSourceArrowsTarget x) ⟶
      pullback (fixedSourceArrowsTarget x) (SSet.const z : Δ[0] ⟶ C))
    (hq : q ≫ pullback.fst _ _ = pullback.snd _ _) :
    endpointOfLift l.lift l.target SSet.ι₁ ≫ q ≫ (fixedSourceTargetFiberIso x z).hom = l.result := by
  apply (cancel_mono (fixedSourceTargetFiberIso x z).inv).1
  simp only [result, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply pullback.hom_ext
  · rw [Category.assoc, hq, endpointOfLift, pullback.lift_snd, pullback.lift_fst]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The endpoint of the transport is independent of the chosen lift
through simplicial homotopy in the original target mapping object. -/
theorem result_homotopy [C.Quasicategory] (l m : CylinderTargetLift a b) :
    Nonempty (SSet.Homotopy l.result m.result) := by
  let : (cylinderMappingFiber x z).KanComplex := cylinderMappingFiber_kanComplex x z
  let p := fixedSourceArrowsTarget x
  let d := cylinderFamilyPrism b
  let q : pullback (SSet.ι₁ ≫ d) p ⟶ pullback p (SSet.const z : Δ[0] ⟶ C) :=
    pullback.lift (pullback.snd (SSet.ι₁ ≫ d) p) (stdSimplex.isTerminalObj₀.from _)
      (by
        rw [SSet.comp_const, ← pullback.condition]
        exact (congrArg (pullback.fst (SSet.ι₁ ≫ d) p ≫ ·)
          (cylinderFamilyPrism_one b)).trans (SSet.comp_const _ _))
  have hq : q ≫ pullback.fst _ _ = pullback.snd _ _ := pullback.lift_fst _ _ _
  let H : SSet.Homotopy (SSet.ι₀ ≫ l.lift) (SSet.ι₀ ≫ m.lift) :=
    simplicialHomotopyOfCylinder (fst B Δ[1] ≫ (a ≫ cylinderToFixedSource x y))
      (by rw [SSet.ι₀_fst_assoc, l.source]) (by rw [SSet.ι₁_fst_assoc, m.source])
  have hH : H.h ≫ p = fst B Δ[1] ≫ SSet.ι₀ ≫ d := by
    change (fst B Δ[1] ≫ a ≫ cylinderToFixedSource x y) ≫ p = _
    rw [Category.assoc, Category.assoc, cylinderToFixedSource_target, cylinderFamilyPrism_zero,
      SSet.comp_const]
  have h := endpointOfLift_homotopy (leftFibrations_fixedSourceArrowsTarget x)
    l.target m.target H hH (q ≫ (fixedSourceTargetFiberIso x z).hom)
  simpa only [l.endpoint_comp q hq, m.endpoint_comp q hq] using h

/-- Families lift from their specified initial endpoint in the actual
fixed-source left fibration. -/
theorem nonempty [C.Quasicategory] (a : B ⟶ cylinderMappingFiber x y)
    (b : B ⟶ cylinderMappingFiber y z) : Nonempty (CylinderTargetLift a b) := by
  let p := fixedSourceArrowsTarget x
  let sq : CommSq (a ≫ cylinderToFixedSource x y) SSet.ι₀ p (cylinderFamilyPrism b) :=
    ⟨by rw [Category.assoc, cylinderToFixedSource_target, SSet.comp_const,
      cylinderFamilyPrism_zero]⟩
  obtain ⟨l⟩ := ((leftAnodyneExtensions_initialCylinderEndpoint B p
    (leftFibrations_fixedSourceArrowsTarget x)).sq_hasLift sq).exists_lift
  exact ⟨⟨l.l, l.fac_right, l.fac_left⟩⟩

/-- Reindex the actual lifting family by a simplicial parameter map. -/
def reindex {T : SSet.{u}} (l : CylinderTargetLift a b) (k : T ⟶ B)
    {a' : T ⟶ cylinderMappingFiber x y} {b' : T ⟶ cylinderMappingFiber y z}
    (ha : k ≫ a = a') (hb : k ≫ b = b') : CylinderTargetLift a' b' where
  lift := (k ▷ Δ[1]) ≫ l.lift
  target := by rw [Category.assoc, l.target, ← cylinderFamilyPrism_precomp, hb]
  source := by rw [SSet.ι₀_comp_assoc, l.source, ← Category.assoc k, ha]

theorem reindex_result {T : SSet.{u}} (l : CylinderTargetLift a b) (k : T ⟶ B)
    {a' : T ⟶ cylinderMappingFiber x y} {b' : T ⟶ cylinderMappingFiber y z}
    (ha : k ≫ a = a') (hb : k ≫ b = b') :
    (l.reindex k ha hb).result = k ≫ l.result := by
  apply (cancel_mono (fixedSourceTargetFiberIso x z).inv).1
  simp only [result, reindex, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, SSet.ι₁_comp_assoc]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A triangle on the original families gives a lift with its long edge
as the endpoint. -/
def ofTriangle {c : B ⟶ cylinderMappingFiber x z} (F : CylinderFamilyTriangle a b c) :
    CylinderTargetLift a b :=
  ⟨F.fixedSourceLift, F.fixedSourceLift_target, F.fixedSourceLift_zero⟩

theorem ofTriangle_result {c : B ⟶ cylinderMappingFiber x z}
    (F : CylinderFamilyTriangle a b c) : (ofTriangle F).result = c := by
  apply (cancel_mono (fixedSourceTargetFiberIso x z).inv).1
  simp only [result, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    exact F.fixedSourceLift_one
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end CylinderTargetLift

/-- Composition of the two whole mapping objects given by transport in
the original fixed-source left fibration. -/
def cylinderPostcomposition [C.Quasicategory] (x y z : C _⦋0⦌) :
    cylinderMappingFiber x y ⊗ cylinderMappingFiber y z ⟶ cylinderMappingFiber x z :=
  (CylinderTargetLift.nonempty (fst _ _) (snd _ _)).some.result

/-- Any lift of an actual family gives, in H, the restriction of
postcomposition on the whole product of the mapping objects. -/
theorem CylinderTargetLift.result_class [C.Quasicategory]
    (l : CylinderTargetLift a b) :
    toKanHomotopyCategory.map l.result =
      toKanHomotopyCategory.map (CartesianMonoidalCategory.lift a b ≫ cylinderPostcomposition x y z) := by
  let : (cylinderMappingFiber x z).KanComplex := cylinderMappingFiber_kanComplex x z
  let L := (CylinderTargetLift.nonempty
    (fst (cylinderMappingFiber x y) (cylinderMappingFiber y z)) (snd _ _)).some
  let M := L.reindex (CartesianMonoidalCategory.lift a b) (lift_fst _ _) (lift_snd _ _)
  have hm := L.reindex_result (CartesianMonoidalCategory.lift a b) (lift_fst a b) (lift_snd a b)
  change _ = toKanHomotopyCategory.map (CartesianMonoidalCategory.lift a b ≫ L.result)
  rw [← hm]
  exact (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 (l.result_homotopy M)

end CylinderTransport

section TransportMap

variable {B C D : SSet.{u}} {x y z : C _⦋0⦌}
  {a : B ⟶ cylinderMappingFiber x y} {b : B ⟶ cylinderMappingFiber y z}

private theorem cylinderToFixedSource_map (f : C ⟶ D) (x y : C _⦋0⦌) :
    cylinderToFixedSource x y ≫ fixedSourceMap f x =
      cylinderMappingFiberMap f x y ≫ cylinderToFixedSource _ _ := by
  apply (fixedSourceArrowsHomEquiv _).injective
  apply Subtype.ext
  have h := cylinderToFixedSource_probe (𝟙 (cylinderMappingFiber x y))
  rw [Category.id_comp] at h
  rw [fixedSourceMap_cylinder, h, cylinderToFixedSource_probe]
  simpa only [Category.id_comp] using
    (cylinderMappingFiberMap_homEquiv f x y (𝟙 (cylinderMappingFiber x y))).symm

private theorem cylinderToFixedSource_mono (x y : C _⦋0⦌) :
    Mono (cylinderToFixedSource x y) := by
  let : Mono (SSet.const y : Δ[0] ⟶ C) :=
    ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  unfold cylinderToFixedSource
  infer_instance

/-- Apply the original simplicial map to a family of lifts. -/
def CylinderTargetLift.map (l : CylinderTargetLift a b) (f : C ⟶ D) :
    CylinderTargetLift (a ≫ cylinderMappingFiberMap f x y)
      (b ≫ cylinderMappingFiberMap f y z) where
  lift := l.lift ≫ fixedSourceMap f x
  target := by rw [Category.assoc, fixedSourceMap_target, ← Category.assoc, l.target,
    familyPrism_postcomp]
  source := by rw [← Category.assoc, l.source, Category.assoc, cylinderToFixedSource_map,
    Category.assoc]

/-- A lift's strict terminal endpoint commutes with the original simplicial map. -/
theorem CylinderTargetLift.map_result (l : CylinderTargetLift a b) (f : C ⟶ D) :
    (l.map f).result = l.result ≫ cylinderMappingFiberMap f x z := by
  let := cylinderToFixedSource_mono (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) z)
  apply (cancel_mono (cylinderToFixedSource _ _)).1
  rw [result_fixedSource, Category.assoc]
  change SSet.ι₁ ≫ l.lift ≫ fixedSourceMap f x =
    l.result ≫ cylinderMappingFiberMap f x z ≫ cylinderToFixedSource _ _
  rw [← cylinderToFixedSource_map, ← Category.assoc l.result, result_fixedSource,
    Category.assoc]

/-- Transport on the two whole mapping objects commutes in H with any
actual simplicial map of quasicategories. -/
theorem cylinderPostcomposition_map [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) (x y z : C _⦋0⦌) :
    toKanHomotopyCategory.map (cylinderPostcomposition x y z ≫ cylinderMappingFiberMap f x z) =
      toKanHomotopyCategory.map ((cylinderMappingFiberMap f x y ⊗ₘ cylinderMappingFiberMap f y z) ≫
        cylinderPostcomposition (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) (f.app (op ⦋0⦌) z)) := by
  let L := (CylinderTargetLift.nonempty (C := C) (x := x) (y := y) (z := z)
    (fst _ _) (snd _ _)).some
  have h := (L.map f).result_class
  rw [CylinderTargetLift.map_result] at h
  rw [show cylinderMappingFiberMap f x y ⊗ₘ cylinderMappingFiberMap f y z =
    CartesianMonoidalCategory.lift (fst _ _ ≫ cylinderMappingFiberMap f x y)
      (snd _ _ ≫ cylinderMappingFiberMap f y z) by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, tensorHom_fst]
    · rw [lift_snd, tensorHom_snd]]
  exact h

end TransportMap

section Coherent

variable {E : SmallSimplicialCategory.{u}}
local notation "N" => simplicialNerveFunctor
local notation "vtx" => coherentNerveVertexEquiv

/-- The original coherent Hom sent to the actual fixed-endpoint cylinder. -/
abbrev coherentHomToCylinder (x y : E) :
    (x ⟶[SSet.{u}] y) ⟶ cylinderMappingFiber ((vtx E).symm x) ((vtx E).symm y) :=
  coherentHomToRightMapping x y ≫ rightMappingSpaceCylinderInclusion _ _

/-- The full coherent composition prism is a triangle on the two Hom
objects and sends its long edge to the original enriched composition. -/
def coherentCylinderTriangle (x y z : E) :
    CylinderFamilyTriangle
      (fst _ _ ≫ coherentHomToCylinder x y)
      (snd _ _ ≫ coherentHomToCylinder y z)
      (eComp SSet.{u} x y z ≫ coherentHomToCylinder x z) where
  triangle := coherentCompositionPrism (𝟙 (x ⟶[SSet.{u}] y)) (𝟙 (y ⟶[SSet.{u}] z))
  edge₀₁ := by
    rw [coherentCompositionPrism_first, Category.comp_id, cylinderFamilyPrism_precomp]
    rfl
  edge₁₂ := by
    rw [coherentCompositionPrism_second, Category.comp_id, cylinderFamilyPrism_precomp]
    rfl
  edge₀₂ := by
    rw [coherentCompositionPrism_long]
    change (((𝟙 (x ⟶[SSet.{u}] y) ⊗ₘ 𝟙 (y ⟶[SSet.{u}] z)) ≫
      eComp SSet.{u} x y z) ▷ Δ[1]) ≫ _ = _
    rw [tensorHom_id, id_whiskerRight, Category.id_comp]
    exact (cylinderFamilyPrism_precomp (eComp SSet.{u} x y z)
      (coherentHomToCylinder x z)).symm

/-- In a coherent nerve, transport in the fixed-source arrow fibration
agrees with the actual enriched postcomposition on the full product. -/
theorem cylinderPostcomposition_coherent [((N).obj E).Quasicategory] (x y z : E) :
    toKanHomotopyCategory.map (eComp SSet.{u} x y z ≫ coherentHomToCylinder x z) =
      toKanHomotopyCategory.map
        ((coherentHomToCylinder x y ⊗ₘ coherentHomToCylinder y z) ≫
          cylinderPostcomposition ((vtx E).symm x) ((vtx E).symm y) ((vtx E).symm z)) := by
  let F := coherentCylinderTriangle x y z
  rw [← CylinderTargetLift.ofTriangle_result F,
    (CylinderTargetLift.ofTriangle F).result_class]
  congr 1
end Coherent

end

end HigherToposTheory
