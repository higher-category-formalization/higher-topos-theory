/-
Copyright (c) 2026 The Higher Topos Theory Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.Algebra.Homology.Single

/-! # Stabilizing the source of a relative chain cone

Extending a map by zero on a stalk in degree `k` adds a stalk in degree `k + 1` to its
actual natural-degree mapping cone. This is the chain-level splitting used in the
terminal stabilization step of Wall's finiteness theorem (HTT Remark 5.4.1.6).
-/

public section

noncomputable section

open CategoryTheory Category Limits Preadditive HomologicalComplex

namespace HigherToposTheory

variable {V : Type*} [Category* V] [Preadditive V] [HasZeroObject V] [HasBinaryBiproducts V]
  {C D : ChainComplex V ℕ}

local notation "stalk[" k ", " F "]" => Functor.obj (single _ (ComplexShape.down ℕ) k) F

private abbrev zeroExtension (f : C ⟶ D) (k : ℕ) (F : V) :
    C ⊞ stalk[k, F] ⟶ D := biprod.fst ≫ f

private theorem downStep (j : ℕ) : (ComplexShape.down ℕ).Rel (j + 1) j := rfl

private theorem downHasPrev (j : ℕ) : ∃ i, (ComplexShape.down ℕ).Rel i j :=
  ⟨j + 1, downStep j⟩

open homotopyCofiber in
omit [HasZeroObject V] in
@[reassoc]
private lemma inlX_coneMap {C' D' : ChainComplex V ℕ} {f : C ⟶ D} {g : C' ⟶ D'}
    (a : Arrow.mk f ⟶ Arrow.mk g) (n : ℕ) :
    inlX f n (n + 1) (downStep n) ≫ (mapArrowHom f g downHasPrev a).f (n + 1) =
      a.left.f n ≫ inlX g n (n + 1) (downStep n) := by
  rw [mapArrowHom, inlX_desc_f]
  simp only [Homotopy.trans_hom, Homotopy.ofEq_hom, Pi.zero_apply, zero_add, add_zero,
    Homotopy.compLeft_hom, inrCompHomotopy_hom g downHasPrev _ _ (downStep n)]

open homotopyCofiber in
omit [HasZeroObject V] in
@[reassoc]
private lemma inrX_coneMap {C' D' : ChainComplex V ℕ} {f : C ⟶ D} {g : C' ⟶ D'}
    (a : Arrow.mk f ⟶ Arrow.mk g) (n : ℕ) :
    inrX f n ≫ (mapArrowHom f g downHasPrev a).f n = a.right.f n ≫ inrX g n := by
  simp [mapArrowHom]

/-- The old cone maps to the stabilized cone by the strict square given by the left
source inclusion and the identity on the target. -/
def wallStabilizedConeInclusion (f : C ⟶ D) (k : ℕ) (F : V) :
    homotopyCofiber f ⟶ homotopyCofiber (biprod.fst ≫ f : C ⊞ stalk[k, F] ⟶ D) :=
  homotopyCofiber.mapArrowHom f (zeroExtension f k F) downHasPrev
    (Arrow.homMk' biprod.inl (𝟙 D) (by simp [zeroExtension]))

private def oldProjection (f : C ⟶ D) (k : ℕ) (F : V) :
    homotopyCofiber (zeroExtension f k F) ⟶ homotopyCofiber f :=
  homotopyCofiber.mapArrowHom (zeroExtension f k F) f downHasPrev
    (Arrow.homMk' biprod.fst (𝟙 D) (by simp [zeroExtension]))

open homotopyCofiber in
private def stalkProjection (f : C ⟶ D) (k : ℕ) (F : V) :
    homotopyCofiber (zeroExtension f k F) ⟶ stalk[k + 1, F] :=
  mkHomToSingle
    (fstX (zeroExtension f k F) (k + 1) k (downStep k) ≫
      (biprod.snd : C ⊞ stalk[k, F] ⟶ _).f k ≫ (singleObjXSelf _ _ _).hom)
    (by
      intro i hi
      have hi' : k + 1 + 1 = i := hi
      subst i
      change d (zeroExtension f k F) _ _ ≫ _ = 0
      rw [d_fstX_assoc (zeroExtension f k F) _ _ _ (downStep (k + 1)) (downStep k),
        neg_comp, assoc, ← Hom.comm_assoc]
      simp [single_obj_d])

open homotopyCofiber in
private def stalkInclusion (f : C ⟶ D) (k : ℕ) (F : V) :
    stalk[k + 1, F] ⟶ homotopyCofiber (zeroExtension f k F) :=
  mkHomFromSingle
    ((singleObjXSelf _ _ _).inv ≫ (biprod.inr : stalk[k, F] ⟶ C ⊞ _).f k ≫
      inlX (zeroExtension f k F) k (k + 1) (downStep k))
    (by
      intro i hi
      have hi' : i = k := Nat.succ.inj hi
      subst i
      have hzero : (biprod.inr : stalk[k, F] ⟶ C ⊞ _) ≫ zeroExtension f k F = 0 := by
        simp [zeroExtension]
      have hinr : (biprod.inr : stalk[k, F] ⟶ C ⊞ _).f k ≫
          (zeroExtension f k F).f k = 0 := by
        simpa only [comp_f, zero_f] using congrArg (fun a => a.f k) hzero
      change _ ≫ d (zeroExtension f k F) _ _ = 0
      cases k with
      | zero =>
        simp only [assoc, inlX_d' (zeroExtension f 0 F) _ _ (downStep 0) (by decide),
          reassoc_of% hinr, zero_comp, comp_zero]
      | succ i =>
        have hd : (biprod.inr : stalk[i + 1, F] ⟶ C ⊞ _).f (i + 1) ≫
            (C ⊞ stalk[i + 1, F]).d (i + 1) i = 0 := by
          rw [Hom.comm, single_obj_d, zero_comp]
        simp only [assoc, inlX_d (zeroExtension f (i + 1) F) _ _ _
          (downStep (i + 1)) (downStep i), comp_add, comp_neg, reassoc_of% hd,
          reassoc_of% hinr, zero_comp, neg_zero, add_zero, comp_zero])

open homotopyCofiber in
private lemma oldInclusion_projection (f : C ⟶ D) (k : ℕ) (F : V) :
    wallStabilizedConeInclusion f k F ≫ oldProjection f k F = 𝟙 _ := by
  rw [wallStabilizedConeInclusion, oldProjection, ← mapArrowHom_comp, ← mapArrowHom_id f downHasPrev]
  congr 1
  ext <;> simp

private lemma oldInclusion_stalkProjection (f : C ⟶ D) (k : ℕ) (F : V) :
    wallStabilizedConeInclusion f k F ≫ stalkProjection f k F = 0 := by
  apply to_single_hom_ext
  simp only [comp_f, zero_f, stalkProjection, mkHomToSingle_f]
  apply homotopyCofiber.ext_from_X f k (k + 1) (downStep k)
  · simp [wallStabilizedConeInclusion, inlX_coneMap_assoc]
  · simp [wallStabilizedConeInclusion, inrX_coneMap_assoc]

private lemma stalkInclusion_oldProjection (f : C ⟶ D) (k : ℕ) (F : V) :
    stalkInclusion f k F ≫ oldProjection f k F = 0 := by
  apply from_single_hom_ext
  simp [stalkInclusion, oldProjection, inlX_coneMap]

private lemma stalkInclusion_stalkProjection (f : C ⟶ D) (k : ℕ) (F : V) :
    stalkInclusion f k F ≫ stalkProjection f k F = 𝟙 _ := by
  apply from_single_hom_ext
  simp [stalkInclusion, stalkProjection]

open homotopyCofiber in
private lemma coneInclusions_total (f : C ⟶ D) (k : ℕ) (F : V) :
    oldProjection f k F ≫ wallStabilizedConeInclusion f k F +
      stalkProjection f k F ≫ stalkInclusion f k F = 𝟙 _ := by
  ext1 n
  simp only [add_f_apply, comp_f, id_f]
  cases n with
  | zero =>
    apply ext_from_X' (zeroExtension f k F) 0 (by decide)
    simp [oldProjection, wallStabilizedConeInclusion, inrX_coneMap, inrX_coneMap_assoc,
      stalkProjection, mkHomToSingle]
  | succ n =>
    apply ext_from_X (zeroExtension f k F) n (n + 1) (downStep n)
    · simp only [comp_add, oldProjection, wallStabilizedConeInclusion,
        inlX_coneMap_assoc, inlX_coneMap, Arrow.homMk'_left]
      by_cases hn : n = k
      · subst n
        calc
          _ = inlX (zeroExtension f k F) k (k + 1) (downStep k) := by
            simpa only [stalkProjection, stalkInclusion, mkHomToSingle_f, mkHomFromSingle_f,
              assoc, inlX_fstX_assoc, id_comp, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
              add_comp] using
              congrArg (fun a => a ≫ inlX (zeroExtension f k F) k (k + 1) (downStep k))
                (biprod_total_f C (stalk[k, F]) k)
          _ = _ := (comp_id _).symm
      · have hzero := isZero_single_obj_X (ComplexShape.down ℕ) k F n hn
        have hsnd : (biprod.snd : C ⊞ stalk[k, F] ⟶ _).f n = 0 := hzero.eq_of_tgt _ _
        have hproj : (stalkProjection f k F).f (n + 1) = 0 :=
          (isZero_single_obj_X (ComplexShape.down ℕ) (k + 1) F (n + 1)
            (fun h => hn (Nat.succ.inj h))).eq_of_tgt _ _
        simpa [hsnd, hproj] using
          congrArg (fun a => a ≫ inlX (zeroExtension f k F) n (n + 1) (downStep n))
            (biprod_total_f C (stalk[k, F]) n)
    · have hproj : inrX (zeroExtension f k F) (n + 1) ≫
          (stalkProjection f k F).f (n + 1) = 0 := by
        by_cases hn : n = k
        · subst n
          simp [stalkProjection]
        · simp [stalkProjection, mkHomToSingle, hn]
      simp [oldProjection, wallStabilizedConeInclusion, inrX_coneMap, inrX_coneMap_assoc,
        reassoc_of% hproj]

/-- A zero extension on a stalk in degree `k` adds that stalk in degree `k + 1`
to the actual natural-degree cone. -/
def wallStabilizedConeIso (f : C ⟶ D) (k : ℕ) (F : V) :
    homotopyCofiber (biprod.fst ≫ f : C ⊞ stalk[k, F] ⟶ D) ≅
      homotopyCofiber f ⊞ stalk[k + 1, F] where
  hom := biprod.lift (oldProjection f k F) (stalkProjection f k F)
  inv := biprod.desc (wallStabilizedConeInclusion f k F) (stalkInclusion f k F)
  hom_inv_id := by
    rw [biprod.lift_desc]
    exact coneInclusions_total f k F
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [oldInclusion_projection, oldInclusion_stalkProjection,
        stalkInclusion_oldProjection, stalkInclusion_stalkProjection]

/-- The chain isomorphism identifies the strict old-cone map with the left summand. -/
@[reassoc (attr := simp)]
theorem wallStabilizedConeInclusion_iso_hom (f : C ⟶ D) (k : ℕ) (F : V) :
    wallStabilizedConeInclusion f k F ≫ (wallStabilizedConeIso f k F).hom = biprod.inl := by
  rw [← biprod.inl_desc (wallStabilizedConeInclusion f k F) (stalkInclusion f k F)]
  change (biprod.inl ≫ (wallStabilizedConeIso f k F).inv) ≫
    (wallStabilizedConeIso f k F).hom = biprod.inl
  simp

end HigherToposTheory
