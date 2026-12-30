module

import HigherToposTheory.Chapter7.ParacompactConstantSheaf

/-!
# Constant sheaves on the real line (HTT Theorem 7.1.0.1)

For a paracompact Hausdorff space `X` and a Kan complex `K`, HTT Theorem 7.1.0.1 identifies the
components of `p_* p^* K` (for a specified adjunction `p^* ⊣ p_*`) with homotopy classes of continuous maps `X ⟶ |K|`. Two continuous maps
therefore land in the same component exactly when they are homotopic.

On the real line every map `f : ℝ ⟶ |K|` is homotopic to the constant map at `f 0` through the
moving family `x ↦ f ((1 - t) x)`. So its component in `p_* p^* K` is the component of a constant
map, and two maps `ℝ ⟶ |K|` land in the same component exactly when their values at `0` are joined
by a path in `|K|`.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open scoped Simplicial

namespace HigherToposTheory.Examples.ParacompactConstantSheaf

noncomputable section

/-- Two continuous maps `X ⟶ |K|` are homotopic exactly when HTT Theorem 7.1.0.1 sends them to
the same component of `p_* p^* K`, for a specified adjunction `adj : p^* ⊣ p_*` and identification
`i : K_*(⊤) ≅ K`. -/
theorem homotopic_iff_component_eq (X : Type) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X]
    {pStar : (sheavesOfSpace (ULift.{1} PUnit.{1}) spaces.{0} : SSet.{1}) ⟶
      (sheavesOfSpace (ULift.{1} X) spaces.{0} : SSet.{1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{0}))
    (K : SSet.{0}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{1} PUnit.{1}) spaces.{0} : SSet.{1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K)))
    (f g : C(X, |K|)) :
    f.Homotopic g ↔
      paracompact_constantSheaf_equiv X adj K K_pt i (Quot.mk _ f) =
        paracompact_constantSheaf_equiv X adj K K_pt i (Quot.mk _ g) := by
  rw [(paracompact_constantSheaf_equiv X adj K K_pt i).injective.eq_iff]
  constructor
  · exact fun h ↦ Quot.sound h
  · intro h
    exact ContinuousMap.Homotopic.equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- The moving contraction `x ↦ f ((1 - t) x)` of a map out of the real line. -/
def contraction {Y : Type} [TopologicalSpace Y] (f : C(ℝ, Y)) :
    ContinuousMap.Homotopy f (ContinuousMap.const ℝ (f 0)) where
  toFun p := f ((1 - (p.1 : ℝ)) * p.2)
  continuous_toFun := f.continuous.comp
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_snd)
  map_zero_left x := by simp
  map_one_left x := by simp

/-- The point sheaf of `K`, with global sections `K` on the nose. -/
abbrev pointSheafIso (K : SSet.{0}) [K.KanComplex] :
    HomotopyCategory.mk (sheafValue (pointSheafFunctor.app (op ⦋0⦌) (spaces.ofKan (KanCat.of K))) ⊤) ≅
      HomotopyCategory.mk (spaces.ofKan (KanCat.of K)) :=
  eqToIso (by rw [sheafValue_pointSheafFunctor_top])

variable (adj : SSet.mapHomotopyCategory (constantSheafPullback ℝ) ⊣
  SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint ℝ) spaces.{0}))

/-- Every map `ℝ ⟶ |K|` lands in the component of `p_* p^* K` of the constant map at its value
at `0`. -/
theorem component_eq_const (K : SSet.{0}) [K.KanComplex] (f : C(ℝ, |K|)) :
    paracompact_constantSheaf_equiv ℝ adj K _ (pointSheafIso K) (Quot.mk _ f) =
      paracompact_constantSheaf_equiv ℝ adj K _ (pointSheafIso K)
        (Quot.mk _ (ContinuousMap.const ℝ (f 0))) :=
  (homotopic_iff_component_eq ℝ adj K _ (pointSheafIso K) f _).1 ⟨contraction f⟩

/-- Two maps `ℝ ⟶ |K|` give the same component of `p_* p^* K` exactly when the constant maps at
their values at `0` are homotopic. -/
theorem component_eq_iff (K : SSet.{0}) [K.KanComplex] (f g : C(ℝ, |K|)) :
    paracompact_constantSheaf_equiv ℝ adj K _ (pointSheafIso K) (Quot.mk _ f) =
        paracompact_constantSheaf_equiv ℝ adj K _ (pointSheafIso K) (Quot.mk _ g) ↔
      (ContinuousMap.const ℝ (f 0)).Homotopic (ContinuousMap.const ℝ (g 0)) := by
  rw [component_eq_const adj K f, component_eq_const adj K g]
  exact (homotopic_iff_component_eq ℝ adj K _ (pointSheafIso K) _ _).symm

/-- The comparison behind the bijection on `ℝ` is the unique morphism adjoint to the constant
sections. -/
example (K : SSet.{0}) [K.KanComplex]
    (e : HomotopyCategory.mk ((constantSheafPullback ℝ).app (op ⦋0⦌)
        (pointSheafFunctor.app (op ⦋0⦌) (spaces.ofKan (KanCat.of K)))) ⟶
      HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of ℝ) K)))
    (he : (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{1} PUnit.{1}) spaces.{0})).map
        (adj.homEquiv (HomotopyCategory.mk _)
          (HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of ℝ) K))) e) =
      (pointSheafGlobalSectionsIso K _ (pointSheafIso K)).hom ≫
        constantSectionsDirectImageHom ℝ K) :
    e = (paracompactConstantSheafIso ℝ adj K _ (pointSheafIso K)).hom :=
  eq_paracompactConstantSheafIso_hom ℝ adj K _ _ e he

/-- The existence form holds for every left adjoint of the direct image, for instance the chosen
one. -/
example (K : SSet.{0}) [K.KanComplex] :
    Nonempty (ContinuousMapHomotopyClasses ℝ |K| ≃
      π₀ (sheafSections
        ((sheafDirectImage (projectionToPoint ℝ) spaces.{0}).app (op ⦋0⦌)
          ((constantSheafPullback ℝ).app (op ⦋0⦌)
            (pointSheafFunctor.app (op ⦋0⦌) (spaces.ofKan (KanCat.of K))))) ⊤)) :=
  paracompact_constantSheaf_bijection ℝ (isQuasicategoryLeftAdjoint_constantSheafPullback ℝ) K
    (pointSheafFunctor.app (op ⦋0⦌) (spaces.ofKan (KanCat.of K))) ⟨pointSheafIso K⟩

end

end HigherToposTheory.Examples.ParacompactConstantSheaf
