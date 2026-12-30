module

public import HigherToposTheory.Chapter4.NaturalJoinMappingComparison
public import HigherToposTheory.Chapter4.FatOvercategory
import HigherToposTheory.Chapter2.RightMappingSpaces
public import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import HigherToposTheory.Chapter2.RelativeOvercategories
public import HigherToposTheory.Chapter2.LeftFibrationTransportSquare
public import HigherToposTheory.Chapter4.DiagramSectionTransport

/-!
# Representable sections and cones with fixed apex

Specialize the natural comparison of the two join mapping spaces to a point
source. This identifies the strict fiber of the original cone category with
sections of the representable left fibration along the diagram, and preserves
the actual cone restriction and ambient postcomposition.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories KanHomotopyCategory
open scoped Simplicial CategoryTheory.Prod

universe v

namespace HigherToposTheory

noncomputable section

variable {K L C D : SSet.{v}}

private abbrev pointMap (x : C _⦋0⦌) : (Δ[0] : SSet.{v}) ⟶ C := SSet.const x

private abbrev apexFiber (p : K ⟶ C) (x : C _⦋0⦌) :=
  simplicialOvercategoryFiber p (pointMap x)

private abbrev apexProbes (p : K ⟶ C) (x : C _⦋0⦌) (T : SSet.{v}) :=
  {f : simplicialJoin T K ⟶ C //
    simplicialJoinInl T K ≫ f = SSet.const x ∧ simplicialJoinInr T K ≫ f = p}

private def apexFiberProbes (p : K ⟶ C) (x : C _⦋0⦌) (T : SSet.{v}) :
    (T ⟶ apexFiber p x) ≃ apexProbes p x T :=
  (simplicialOvercategoryFiberHomEquiv p (pointMap x) T).trans <|
    (Equiv.refl _).subtypeEquiv fun _ ↦ by simp only [Equiv.refl_apply, SSet.comp_const]

private theorem apexFiberProbes_naturality (p : K ⟶ C) (x : C _⦋0⦌) {T U : SSet.{v}}
    (i : T ⟶ U) (f : U ⟶ apexFiber p x) :
    (apexFiberProbes p x T (i ≫ f)).val =
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 K) ≫ (apexFiberProbes p x U f).val :=
  simplicialOvercategoryFiberHomEquiv_naturality p (pointMap x) i f

private def tensorPointIso (T : SSet.{v}) : T ⊗ (Δ[0] : SSet.{v}) ≅ T where
  hom := fst _ _
  inv := lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from T)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := lift_fst _ _

private def apexProbeUnitIso (K T : SSet.{v}) :
    simplicialJoin (T ⊗ (Δ[0] : SSet.{v})) K ≅ simplicialJoin T K :=
  simplicialJoinBifunctor.mapIso ((tensorPointIso T).prod (Iso.refl K))

private def apexToJoinProbes (p : K ⟶ C) (x : C _⦋0⦌) (T : SSet.{v}) :
    apexProbes p x T ≃
      {f : simplicialJoin (T ⊗ (Δ[0] : SSet.{v})) K ⟶ C //
        simplicialJoinInl _ K ≫ f = snd T Δ[0] ≫ pointMap x ∧
        simplicialJoinInr _ K ≫ f = p} := by
  let J := apexProbeUnitIso K T
  let e := J.symm.homCongr (Iso.refl C)
  refine e.subtypeEquiv (fun f ↦ ?_)
  have he : e f = J.hom ≫ f := by
    change (J.hom ≫ f) ≫ 𝟙 C = J.hom ≫ f
    exact Category.comp_id _
  have hl : simplicialJoinInl (T ⊗ (Δ[0] : SSet.{v})) K ≫ J.hom =
        (tensorPointIso T).hom ≫ simplicialJoinInl T K :=
    simplicialJoinInl_naturality _ _
  have hr : simplicialJoinInr (T ⊗ (Δ[0] : SSet.{v})) K ≫ J.hom =
        simplicialJoinInr T K :=
    (simplicialJoinInr_naturality _ _).trans (Category.id_comp _)
  rw [he, reassoc_of% hl, reassoc_of% hr]
  change (_ = SSet.const x ∧ _) ↔
    (_ = snd T Δ[0] ≫ SSet.const x ∧ _)
  have hx : snd T Δ[0] ≫ (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) =
      (tensorPointIso T).hom ≫ (SSet.const x : T ⟶ C) := by
    rw [SSet.comp_const, SSet.comp_const]
  rw [hx, cancel_epi]

private def apexJoinHomEquiv (p : K ⟶ C) (x : C _⦋0⦌) (T : SSet.{v}) :
    (T ⟶ apexFiber p x) ≃ (T ⟶ joinLeftMapping (pointMap x) p) :=
  (apexFiberProbes p x T).trans
    ((apexToJoinProbes p x T).trans (joinLeftMappingHomEquiv (pointMap x) p T).symm)

private theorem apexJoinHomEquiv_generic (p : K ⟶ C) (x : C _⦋0⦌) (T : SSet.{v})
    (f : T ⟶ apexFiber p x) :
    (joinLeftMappingHomEquiv (pointMap x) p T (apexJoinHomEquiv p x T f)).val =
      (apexProbeUnitIso K T).hom ≫ (apexFiberProbes p x T f).val := by
  simp only [apexJoinHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  unfold apexToJoinProbes
  change ((apexProbeUnitIso K T).hom ≫ (apexFiberProbes p x T f).val) ≫ 𝟙 C = _
  exact Category.comp_id _

private theorem apexJoinHomEquiv_naturality (p : K ⟶ C) (x : C _⦋0⦌) {T U : SSet.{v}}
    (i : T ⟶ U) (f : U ⟶ apexFiber p x) :
    apexJoinHomEquiv p x T (i ≫ f) = i ≫ apexJoinHomEquiv p x U f := by
  apply (joinLeftMappingHomEquiv (pointMap x) p T).injective
  apply Subtype.ext
  rw [apexJoinHomEquiv_generic, apexFiberProbes_naturality, joinLeftMappingHomEquiv_naturality,
    apexJoinHomEquiv_generic, ← Category.assoc, ← Category.assoc]
  unfold apexProbeUnitIso
  simp only [Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom, ← Functor.map_comp]
  congr 1

/-- The left-parameter mapping object with point source is the strict cone fiber. -/
def overcategoryFiberJoinIso (p : K ⟶ C) (x : C _⦋0⦌) :
    simplicialOvercategoryFiber p (SSet.const x) ≅ joinLeftMapping (SSet.const x : Δ[0] ⟶ C) p where
  hom := apexJoinHomEquiv p x _ (𝟙 _)
  inv := (apexJoinHomEquiv p x _).symm (𝟙 _)
  hom_inv_id := by
    apply (apexJoinHomEquiv p x _).injective
    rw [apexJoinHomEquiv_naturality, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← apexJoinHomEquiv_naturality, Category.comp_id, Equiv.apply_symm_apply]

/-- On a probe, the comparison drops the extra point factor on the left of the join
and leaves the diagram unchanged. -/
theorem joinLeftMappingHomEquiv_overcategoryFiberJoinIso (p : K ⟶ C) (x : C _⦋0⦌)
    (T : SSet.{v}) (f : T ⟶ simplicialOvercategoryFiber p (SSet.const x)) :
    (joinLeftMappingHomEquiv (SSet.const x : Δ[0] ⟶ C) p T
      (f ≫ (overcategoryFiberJoinIso p x).hom)).val =
      simplicialJoinBifunctor.map (fst T Δ[0] ×ₘ 𝟙 K) ≫
        (simplicialOvercategoryFiberHomEquiv p (SSet.const x) T f).val := by
  change (joinLeftMappingHomEquiv (pointMap x) p T
    (f ≫ apexJoinHomEquiv p x _ (𝟙 _))).val = _
  rw [← apexJoinHomEquiv_naturality, Category.comp_id]
  exact apexJoinHomEquiv_generic p x T f

/-- The strict cone fiber map along a simultaneous restriction and change of ambient category. -/
abbrev overcategoryApexFiberChange (p : K ⟶ C) (x : C _⦋0⦌)
    (i : L ⟶ K) (F : C ⟶ D) {q : L ⟶ D} (h : i ≫ p ≫ F = q) :
    simplicialOvercategoryFiber p (SSet.const x) ⟶
      simplicialOvercategoryFiber q (SSet.const (F.app _ x)) :=
  fibreMapOfSquare (simplicialOvercategoryChange_projection p i F h) (SSet.const_comp x F)

/-- The identification with the left-parameter model respects changes of the cone
diagram and the ambient category. -/
theorem overcategoryFiberJoinIso_change (p : K ⟶ C) (x : C _⦋0⦌)
    (i : L ⟶ K) (F : C ⟶ D) {q : L ⟶ D} (h : i ≫ p ≫ F = q) :
    overcategoryApexFiberChange p x i F h ≫ (overcategoryFiberJoinIso q (F.app _ x)).hom =
      (overcategoryFiberJoinIso p x).hom ≫ joinLeftMappingChange (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) p (𝟙 _) i F ((Category.id_comp _).trans (SSet.const_comp x F)) h := by
  let T := apexFiber p x
  apply (joinLeftMappingHomEquiv (SSet.const (F.app _ x) : (Δ[0] : SSet.{v}) ⟶ D) q T).injective
  apply Subtype.ext
  change (joinLeftMappingHomEquiv _ _ T
    (overcategoryApexFiberChange p x i F h ≫ apexJoinHomEquiv q (F.app _ x) _ (𝟙 _))).val =
      (joinLeftMappingHomEquiv _ _ T
        (apexJoinHomEquiv p x _ (𝟙 _) ≫ joinLeftMappingChange (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) p _ i F _ h)).val
  rw [← apexJoinHomEquiv_naturality, Category.comp_id, joinLeftMappingHomEquiv_change,
    apexJoinHomEquiv_generic, apexJoinHomEquiv_generic]
  have hp : (apexFiberProbes q (F.app _ x) T (overcategoryApexFiberChange p x i F h)).val =
      simplicialJoinBifunctor.map (𝟙 T ×ₘ i) ≫ (apexFiberProbes p x T (𝟙 T)).val ≫ F := by
    change (simplicialOvercategoryFiberHomEquiv q (pointMap (F.app _ x)) T
      (overcategoryApexFiberChange p x i F h)).val =
        simplicialJoinBifunctor.map (𝟙 T ×ₘ i) ≫
          (simplicialOvercategoryFiberHomEquiv p (pointMap x) T (𝟙 T)).val ≫ F
    rw [simplicialOvercategoryFiberHomEquiv_val, simplicialOvercategoryFiberHomEquiv_val,
      Category.id_comp]
    rw [overcategoryApexFiberChange, fibreMapOfSquare_fst, simplicialOvercategoryHomEquiv_change]
  rw [hp]
  simp only [apexProbeUnitIso, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom, tensorHom_id,
    ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id, id_whiskerRight]

/-- The strict fiber at the specified apex, as a Kan homotopy type. -/
abbrev kanOvercategoryApexFiber [C.Quasicategory] (p : K ⟶ C) (x : C _⦋0⦌) : KanHomotopyCategory.{v} :=
  ⟨simplicialOvercategoryFiber p (SSet.const x), kanComplex_simplicialOvercategoryFiber p (SSet.const x)⟩

/-- Cones with a fixed apex give the homotopy type of sections of the representable
left fibration over the diagram. -/
def overcategoryFiberSectionsIso [C.Quasicategory] (p : K ⟶ C) (x : C _⦋0⦌) :
    kanOvercategoryApexFiber p x ≅ kanJoinRightMapping (SSet.const x : Δ[0] ⟶ C) p :=
  kanClassIso (overcategoryFiberJoinIso p x) ≪≫ joinMappingHomotopyIso (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) p

/-- The section comparison first identifies cones with the left-parameter mapping space,
then changes to the right-parameter model in the Kan homotopy category. -/
theorem overcategoryFiberSectionsIso_eq [C.Quasicategory] (p : K ⟶ C) (x : C _⦋0⦌) :
    overcategoryFiberSectionsIso p x =
      kanClassIso (overcategoryFiberJoinIso p x) ≪≫
        joinMappingHomotopyIso (SSet.const x : Δ[0] ⟶ C) p :=
  by unfold overcategoryFiberSectionsIso; rfl

/-- The comparison of strict cone fibers with representable sections intertwines the actual
restriction and postcomposition map, including when the ambient category changes. -/
theorem overcategoryFiberSectionsIso_change [C.Quasicategory] [D.Quasicategory]
    (p : K ⟶ C) (x : C _⦋0⦌) (i : L ⟶ K) (F : C ⟶ D) {q : L ⟶ D}
    (h : i ≫ p ≫ F = q) :
    classOf (X := kanOvercategoryApexFiber p x) (Y := kanOvercategoryApexFiber q (F.app _ x)) (overcategoryApexFiberChange p x i F h) ≫
        (overcategoryFiberSectionsIso q (F.app _ x)).hom =
      (overcategoryFiberSectionsIso p x).hom ≫ classOf (X := kanJoinRightMapping (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) p)
        (Y := kanJoinRightMapping (SSet.const (F.app _ x) : (Δ[0] : SSet.{v}) ⟶ D) q)
        (joinRightMappingChange (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) p (𝟙 _) i F ((Category.id_comp _).trans (SSet.const_comp x F)) h) := by
  have h' := congrArg (classOf (X := kanOvercategoryApexFiber p x)
    (Y := kanJoinLeftMapping (SSet.const (F.app _ x) : (Δ[0] : SSet.{v}) ⟶ D) q)) (overcategoryFiberJoinIso_change p x i F h)
  simp only [overcategoryFiberSectionsIso_eq, Iso.trans_hom, kanClassIso_hom, ← Category.assoc]
  rw [← classOf_comp (Y := kanOvercategoryApexFiber q (F.app _ x)), h',
    classOf_comp (Y := kanJoinLeftMapping (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) p), Category.assoc,
    joinMappingHomotopyIso_naturality, ← Category.assoc]

private theorem overcategoryRestrict_eq_change_id {K L C : SSet.{v}}
    (p : K ⟶ C) (i : L ⟶ K) {q : L ⟶ C} (h : i ≫ p = q) :
    simplicialOvercategoryRestrict i h =
      simplicialOvercategoryChange p i (𝟙 C) ((Category.comp_id _).trans h) := by
  let T := simplicialOvercategory p
  apply (simplicialOvercategoryHomEquiv q T).injective
  apply Subtype.ext
  rw [← Category.id_comp (simplicialOvercategoryRestrict i h), simplicialOvercategoryHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryChange p i (𝟙 C) ((Category.comp_id _).trans h)),
    simplicialOvercategoryHomEquiv_change, Category.comp_id]

private theorem apexFiberChange_eq_fiberRestrict {K L C : SSet.{v}}
    (p : K ⟶ C) (i : L ⟶ K) {q : L ⟶ C} (h : i ≫ p = q) (x : C _⦋0⦌) :
    overcategoryApexFiberChange p x i (𝟙 C) ((Category.comp_id _).trans h) =
      simplicialOvercategoryFiberRestrict i h (SSet.const x) := by
  apply pullback.hom_ext
  · rw [fibreMapOfSquare_fst]
    change _ = simplicialOvercategoryFiberRestrict i h (SSet.const x) ≫
      pullback.fst (simplicialOvercategoryProjection q) (SSet.const x)
    rw [simplicialOvercategoryFiberRestrict_fst, overcategoryRestrict_eq_change_id p i h]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Restricting the original fixed-apex cone restricts its representable section family. -/
theorem overcategoryFiberSectionsIso_restrict {K L C : SSet.{v}} [C.Quasicategory]
    (p : K ⟶ C) (i : L ⟶ K) {q : L ⟶ C} (h : i ≫ p = q) (x : C _⦋0⦌) :
    classOf (X := kanOvercategoryApexFiber p x) (Y := kanOvercategoryApexFiber q x)
      (simplicialOvercategoryFiberRestrict i h (SSet.const x)) ≫ (overcategoryFiberSectionsIso q x).hom =
      (overcategoryFiberSectionsIso p x).hom ≫ classOf
        (X := kanJoinRightMapping (SSet.const x : Δ[0] ⟶ C) p)
        (Y := kanJoinRightMapping (SSet.const x : Δ[0] ⟶ C) q)
        (sectionSpaceRestrictTo (simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ C)) i h) := by
  have e := overcategoryFiberSectionsIso_change p x i (𝟙 C) ((Category.comp_id _).trans h)
  change classOf (X := kanOvercategoryApexFiber p x) (Y := kanOvercategoryApexFiber q x)
    (overcategoryApexFiberChange p x i (𝟙 C) ((Category.comp_id _).trans h)) ≫
      (overcategoryFiberSectionsIso q x).hom = _ ≫ classOf
        (X := kanJoinRightMapping (SSet.const x : Δ[0] ⟶ C) p)
        (Y := kanJoinRightMapping (SSet.const x : Δ[0] ⟶ C) q)
        (joinRightMappingChange (SSet.const x : Δ[0] ⟶ C) p (𝟙 _) i (𝟙 C)
          ((Category.id_comp _).trans (Category.comp_id _)) ((Category.comp_id _).trans h)) at e
  rw [apexFiberChange_eq_fiberRestrict p i h x,
    joinRightMappingChange_eq_sectionSpaceRestrictTo (SSet.const x : Δ[0] ⟶ C) p i h] at e
  exact e


end

end HigherToposTheory
