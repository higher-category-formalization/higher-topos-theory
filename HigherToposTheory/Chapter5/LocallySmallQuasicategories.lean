module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter2.RightMappingComparison
public import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import HigherToposTheory.Chapter5.SmallQuasicategoryExhaustion
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexEvaluation
import Mathlib.CategoryTheory.Types.Basic
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter1.SimplicialJoinDegreewise
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.SimplicialJoinDegreewise
import all HigherToposTheory.Chapter2.RightMappingComparison

/-!
# Local smallness of quasicategories

HTT Proposition 5.4.1.7 (April 2017, printed p. 423,
[PDF p. 441](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=441)).

For a full subcategory on a small collection of vertices, fix a small Kan
model for each right mapping space. Starting with those vertices and the
images of the models, enlarge the subcomplex at each stage by ambient
inner-horn fillers and the restrictions of the chosen mapping-space
homotopies. Finite probes factor through the sequential union, so the
union is a quasicategory and its right mapping spaces contain the model
maps and the restricted homotopies. The resulting inclusion is a
categorical equivalence by the mapping-space criterion and surjectivity
on vertices. For the reverse implication, use the full subcategory
spanned by a pair of vertices and the actual isomorphism of right
mapping spaces induced by inclusion.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap

universe v u

namespace HigherToposTheory

noncomputable section

private theorem smallSubcomplexRange {X C : SSet.{u}}
    (hX : FunctorToTypes.Small.{v} X) (f : X ⟶ C) :
    FunctorToTypes.Small.{v} (Subcomplex.range f).toSSet := by
  intro d
  let := hX d
  exact small_range (f.app d)

private theorem smallSubcomplexUnion {C : SSet.{u}} {I : Type*} [Small.{v} I]
    (A : I → C.Subcomplex) (h : ∀ i, FunctorToTypes.Small.{v} (A i).toSSet) :
    FunctorToTypes.Small.{v} (⨆ i, A i).toSSet := by
  intro d
  let (i : I) := h i d
  refine small_of_surjective (f := fun z : Σ i, (A i).toSSet.obj d =>
    ⟨z.2.val, (le_iSup A z.1) _ z.2.property⟩) ?_
  rintro ⟨x, hx⟩
  change x ∈ (⨆ i, A i).obj d at hx
  rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  exact ⟨⟨i, ⟨x, hi⟩⟩, rfl⟩

private theorem smallSubcomplexSup {C : SSet.{u}} {A B : C.Subcomplex}
    (hA : FunctorToTypes.Small.{v} A.toSSet) (hB : FunctorToTypes.Small.{v} B.toSSet) :
    FunctorToTypes.Small.{v} (A ⊔ B).toSSet := by
  rw [← show (⨆ b : Bool, cond b A B) = A ⊔ B by simp [iSup_bool_eq]]
  exact smallSubcomplexUnion _ fun b => Bool.rec hB hA b

private theorem smallStdSimplex (n : ℕ) : FunctorToTypes.Small.{v} (Δ[n] : SSet.{u}) := by
  intro d
  let : Finite ((Δ[n] : SSet.{u}).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  infer_instance

private theorem smallRightMappingSpace {C : SSet.{u}} (h : FunctorToTypes.Small.{v} C)
    (x y : C _⦋0⦌) : FunctorToTypes.Small.{v} (rightMappingSpace x y) := by
  intro d
  rcases d with ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    let := h (op ⦋n + 1⦌)
    exact small_of_injective
      (f := fun t => SSet.yonedaEquiv ((rightMappingSpaceStdSimplexEquiv x y n)
        (SSet.yonedaEquiv.symm t)).val)
      (fun a b hab => SSet.yonedaEquiv.symm.injective
        ((rightMappingSpaceStdSimplexEquiv x y n).injective
          (Subtype.ext (SSet.yonedaEquiv.injective hab))))

private theorem selectedVertexSmall {C : SSet.{u}} (S : Set (C _⦋0⦌)) [Small.{v} S] :
    Small.{v} ((fullSubcategory C (fun x => HomotopyCategory.objEquiv x ∈ S)).toSSet _⦋0⦌) :=
  small_of_injective
    (f := fun x => (⟨x.val, (mem_fullSubcategory_obj_zero _ _).mp x.property⟩ : S))
    (fun _ _ h => Subtype.ext (congrArg (Subtype.val (p := (· ∈ S))) h))

private theorem smallInitialVertices {C : SSet.{u}} [Small.{v} (C _⦋0⦌)] :
    FunctorToTypes.Small.{v} (⨆ x : C _⦋0⦌, Subcomplex.range (SSet.const x :
      (Δ[0] : SSet.{u}) ⟶ C)).toSSet :=
  smallSubcomplexUnion _ fun x => smallSubcomplexRange (smallStdSimplex 0) (SSet.const x)

private theorem smallInnerHornMap {X : SSet.{u}} (h : FunctorToTypes.Small.{v} X) :
    Small.{v} (InnerHornMap X) := by
  let hhorn (n : ℕ) (i : {i : Fin (n + 3) // 0 < i ∧ i < Fin.last (n + 2)}) :
      Small.{v} ((Λ[n + 2, i.val] : SSet.{u}) ⟶ X) := by
    let := h (op ⦋n + 1⦌)
    refine small_of_injective (f := fun f (j : { j : Fin (n + 3) // j ≠ i.val }) =>
      f.app _ (SSet.horn.face i.val j.val j.property)) ?_
    intro f g e
    exact SSet.horn.hom_ext f g fun j hj => congrFun e ⟨j, hj⟩
  let (n : ℕ) : Small.{v} (Σ i : {i : Fin (n + 3) // 0 < i ∧ i < Fin.last (n + 2)},
      (Λ[n + 2, i.val] : SSet.{u}) ⟶ X) := by
    let (i : {i : Fin (n + 3) // 0 < i ∧ i < Fin.last (n + 2)}) := hhorn n i
    infer_instance
  infer_instance

private theorem smallTensor {A B : SSet.{u}} (hA : FunctorToTypes.Small.{v} A)
    (hB : FunctorToTypes.Small.{v} B) : FunctorToTypes.Small.{v} (A ⊗ B) := by
  intro d
  let := hA d
  let := hB d
  change Small.{v} (A.obj d × B.obj d)
  infer_instance

private theorem smallTerminalAugmentation {A : SSet.{u}} (h : FunctorToTypes.Small.{v} A)
    (d : AugmentedSimplexCategoryᵒᵖ) :
    Small.{v} ((terminalAugmentation.obj A).obj d) := by
  rcases d with ⟨d⟩
  induction d using WithInitial.rec with
  | star =>
    rw [terminalAugmentation_empty]
    infer_instance
  | of s =>
    rw [terminalAugmentation_obj_of]
    exact h (op s)

private theorem smallJoin {A B : SSet.{u}} (hA : FunctorToTypes.Small.{v} A)
    (hB : FunctorToTypes.Small.{v} B) : FunctorToTypes.Small.{v} (simplicialJoin A B) := by
  intro d
  let (j : Fin (augmentedOrdinalSize (WithInitial.of d.unop) + 1)) : Small.{v} (simplicialJoinCutTerms A B d j) := by
    change Small.{v} ((terminalAugmentation.obj A).obj _ × (terminalAugmentation.obj B).obj _)
    exact @small_prod.{v,u,u} _ _ (smallTerminalAugmentation hA _) (smallTerminalAugmentation hB _)
  exact small_of_surjective (simplicialJoinDegreeEquiv A B d).surjective

set_option backward.isDefEq.respectTransparency false in
private theorem rightMapMono {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] (x y : X _⦋0⦌) :
    Mono (rightMappingSpaceMap f x y) := by
  constructor
  intro T g h e
  apply (rightMappingSpaceHomEquiv T x y).injective
  apply Subtype.ext
  apply (cancel_mono f).mp
  simpa only [rightMappingSpaceMap_homEquiv] using congrArg
    (fun q => (rightMappingSpaceHomEquiv T
      (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) q).val) e

set_option backward.isDefEq.respectTransparency false in
private theorem rightMapLift {C T : SSet.{u}} (A : C.Subcomplex) (x y : A.toSSet _⦋0⦌)
    (g : T ⟶ rightMappingSpace x.val y.val)
    (h : Subcomplex.range (rightMappingSpaceHomEquiv T x.val y.val g).val ≤ A) :
    ∃ l : T ⟶ rightMappingSpace x y, l ≫ rightMappingSpaceMap A.ι x y = g := by
  let a := rightMappingSpaceHomEquiv T x.val y.val g
  let b := A.lift a.val h
  have hb : b ≫ A.ι = a.val := Subcomplex.lift_ι _ _
  let d := rightMappingSpaceHomEquiv T x y
  have hleft : simplicialJoinInl T Δ[0] ≫ b = SSet.const x := by
    apply (cancel_mono A.ι).1
    rw [Category.assoc, hb, a.property.1, SSet.const_comp]
    rfl
  have hright : simplicialJoinInr T Δ[0] ≫ b = SSet.const y := by
    apply (cancel_mono A.ι).1
    rw [Category.assoc, hb, a.property.2, SSet.const_comp]
    rfl
  use d.symm ⟨b, hleft, hright⟩
  apply (rightMappingSpaceHomEquiv T x.val y.val).injective
  apply Subtype.ext
  calc
    _ = (d (d.symm ⟨b, hleft, hright⟩)).val ≫ A.ι :=
      rightMappingSpaceMap_homEquiv A.ι x y _
    _ = _ := by rw [Equiv.apply_symm_apply]; exact hb

/-- Being represented by a degreewise small Kan complex, in a possibly larger
simplicial universe. -/
@[expose]
def IsEssentiallySmallSpace (X : SSet.{u}) : Prop :=
  ∃ K : SSet.{u}, FunctorToTypes.Small.{v} K ∧ K.KanComplex ∧
    ∃ f : K ⟶ X, simplicialGeometricWeakEquivalences f

/-- Being categorically equivalent to a degreewise small quasicategory. -/
@[expose]
def IsEssentiallySmallQuasicategory (C : SSet.{u}) : Prop :=
  ∃ D : SSet.{u}, FunctorToTypes.Small.{v} D ∧ D.Quasicategory ∧
    ∃ f : D ⟶ C, categoricalEquivalences f

private structure MappingModel (X : SSet.{u}) where
  smallModel : SSet.{u}
  isSmall : FunctorToTypes.Small.{v} smallModel
  inclusion : smallModel ⟶ X
  retraction : X ⟶ smallModel
  rightHomotopy : SSet.Homotopy (retraction ≫ inclusion) (𝟙 X)

private theorem geometricEquivalence_iff_homotopyInverse {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    simplicialGeometricWeakEquivalences f ↔ HasSimplicialHomotopyInverse f :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).trans
    (isIso_toKanHomotopyCategory_map_iff_of_kan f)

private def chooseModel {X : SSet.{u}} [X.KanComplex]
    (h : IsEssentiallySmallSpace.{v} X) : MappingModel.{v} X :=
  Classical.choice (show Nonempty (MappingModel.{v} X) from by
    obtain ⟨K, hs, hKan, f, hf⟩ := h
    let : K.KanComplex := hKan
    obtain ⟨g, _, ⟨G⟩⟩ := (geometricEquivalence_iff_homotopyInverse f).1 hf
    exact ⟨⟨K, hs, f, g, G⟩⟩)

variable {C : SSet.{u}} [C.Quasicategory]

private def modelRange {x y : C _⦋0⦌} (M : MappingModel.{v} (rightMappingSpace x y)) :
    C.Subcomplex :=
  Subcomplex.range (rightMappingSpaceHomEquiv _ x y M.inclusion).val

omit [C.Quasicategory] in
private theorem smallModelRange {x y : C _⦋0⦌} (M : MappingModel.{v} (rightMappingSpace x y)) :
    FunctorToTypes.Small.{v} (modelRange M).toSSet :=
  smallSubcomplexRange (smallJoin M.isSmall (smallStdSimplex 0)) _

private def modelHomotopy {A : C.Subcomplex} (x y : A.toSSet _⦋0⦌)
    (M : MappingModel.{v} (rightMappingSpace x.val y.val)) :
    (rightMappingSpace x y ⊗ (Δ[1] : SSet.{u})) ⟶ rightMappingSpace x.val y.val :=
  rightMappingSpaceMap A.ι x y ▷ Δ[1] ≫ M.rightHomotopy.h

private def homotopyRange {A : C.Subcomplex} (x y : A.toSSet _⦋0⦌)
    (M : MappingModel.{v} (rightMappingSpace x.val y.val)) : C.Subcomplex :=
  Subcomplex.range (rightMappingSpaceHomEquiv _ x.val y.val (modelHomotopy x y M)).val

omit [C.Quasicategory] in
private theorem smallHomotopyRange {A : C.Subcomplex} (h : FunctorToTypes.Small.{v} A.toSSet)
    (x y : A.toSSet _⦋0⦌) (M : MappingModel.{v} (rightMappingSpace x.val y.val)) :
    FunctorToTypes.Small.{v} (homotopyRange x y M).toSSet :=
  smallSubcomplexRange (smallJoin (smallTensor (smallRightMappingSpace h x y) (smallStdSimplex 1))
    (smallStdSimplex 0)) _

private def chosenAmbientFiller {A : C.Subcomplex} (σ : InnerHornMap A.toSSet) :
    (Δ[σ.1 + 2] : SSet.{u}) ⟶ C :=
  (SSet.Quasicategory.hornFilling σ.2.1.2.1 σ.2.1.2.2 (σ.2.2 ≫ A.ι)).choose

private theorem chosenAmbientFiller_spec {A : C.Subcomplex} (σ : InnerHornMap A.toSSet) :
    σ.2.2 ≫ A.ι = Λ[σ.1 + 2, σ.2.1.val].ι ≫ chosenAmbientFiller σ :=
  (SSet.Quasicategory.hornFilling σ.2.1.2.1 σ.2.1.2.2 (σ.2.2 ≫ A.ι)).choose_spec

private def smallModelStage
    (M : ∀ x y : C _⦋0⦌, MappingModel.{v} (rightMappingSpace x y)) :
    ℕ → C.Subcomplex :=
  Nat.rec (motive := fun _ => C.Subcomplex)
    ((⨆ x : C _⦋0⦌, Subcomplex.range (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) ⊔
      (⨆ xy : C _⦋0⦌ × C _⦋0⦌, modelRange (M xy.1 xy.2)))
    fun _ A => A ⊔ ((⨆ σ : InnerHornMap A.toSSet, Subcomplex.range (chosenAmbientFiller σ)) ⊔
      (⨆ xy : A.toSSet _⦋0⦌ × A.toSSet _⦋0⦌, homotopyRange xy.1 xy.2 (M xy.1.val xy.2.val)))

private theorem smallModelStage_mono
    (M : ∀ x y : C _⦋0⦌, MappingModel.{v} (rightMappingSpace x y)) :
    Monotone (smallModelStage M) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem smallModelStage_small [Small.{v} (C _⦋0⦌)]
    (M : ∀ x y : C _⦋0⦌, MappingModel.{v} (rightMappingSpace x y)) (n : ℕ) :
    FunctorToTypes.Small.{v} (smallModelStage M n).toSSet := by
  induction n with
  | zero =>
    exact smallSubcomplexSup (smallInitialVertices (C := C))
      (smallSubcomplexUnion _ fun xy => smallModelRange (M xy.1 xy.2))
  | succ n ih =>
    let A := smallModelStage M n
    have hh : Small.{v} (InnerHornMap A.toSSet) := smallInnerHornMap ih
    have hv : Small.{v} (A.toSSet _⦋0⦌) := ih (op ⦋0⦌)
    refine smallSubcomplexSup (A := A) ih (smallSubcomplexSup ?_ ?_)
    · exact @smallSubcomplexUnion (C := C) (I := InnerHornMap A.toSSet) hh _
        (fun σ => smallSubcomplexRange (smallStdSimplex (σ.1 + 2)) _)
    · exact @smallSubcomplexUnion (C := C) (I := (A.toSSet _⦋0⦌) × (A.toSSet _⦋0⦌))
        (@small_prod.{v,u,u} _ _ hv hv) _
        (fun xy => smallHomotopyRange ih xy.1 xy.2 (M xy.1.val xy.2.val))

private abbrev smallModelUnion
    (M : ∀ x y : C _⦋0⦌, MappingModel.{v} (rightMappingSpace x y)) : C.Subcomplex :=
  ⨆ n, smallModelStage M n

private theorem finiteFactorsThroughUnion {K : SSet.{u}} [K.Finite]
    (M : ∀ x y : C _⦋0⦌, MappingModel.{v} (rightMappingSpace x y))
    (f : K ⟶ (smallModelUnion M).toSSet) :
    ∃ (n : ℕ) (g : K ⟶ (smallModelStage M n).toSSet),
      g ≫ Subcomplex.homOfLE (le_iSup (smallModelStage M) n) = f := by
  let A := smallModelStage M
  let F := (smallModelStage_mono M).functor
  let c := Preorder.colimitCoconeOfIsLUB F (isLUB_iSup (f := A))
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsCardinalFiltered ℕ Cardinal.aleph0.{u} :=
    (isCardinalFiltered_aleph0_iff ℕ).mpr inferInstance
  exact IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{u}
    (isColimitOfPreserves SSet.Subcomplex.toSSetFunctor c.isColimit) f

private theorem quasicategory_smallModelUnion
    (M : ∀ x y : C _⦋0⦌, MappingModel.{v} (rightMappingSpace x y)) :
    (smallModelUnion M).toSSet.Quasicategory := by
  constructor
  intro n i f hi₀ hiₙ
  obtain ⟨m, g, hg⟩ := finiteFactorsThroughUnion M f
  let σ : InnerHornMap (smallModelStage M m).toSSet := ⟨n, ⟨i, hi₀, hiₙ⟩, g⟩
  have hle : Subcomplex.range (chosenAmbientFiller σ) ≤ smallModelUnion M :=
    (le_iSup (fun τ => Subcomplex.range (chosenAmbientFiller τ)) σ).trans
      ((le_sup_left.trans le_sup_right).trans (le_iSup (smallModelStage M) (m + 1)))
  refine ⟨(smallModelUnion M).lift (chosenAmbientFiller σ) hle, ?_⟩
  rw [← cancel_mono (smallModelUnion M).ι, Category.assoc]
  exact (congrArg (· ≫ (smallModelUnion M).ι) hg).symm.trans (chosenAmbientFiller_spec σ)

private theorem allVerticesInStage
    (M : ∀ x y : C _⦋0⦌, MappingModel.{v} (rightMappingSpace x y))
    (n : ℕ) (x : C _⦋0⦌) : x ∈ (smallModelStage M n).obj (op ⦋0⦌) := by
  have h₀ : x ∈ (Subcomplex.range (SSet.const x :
    (Δ[0] : SSet.{u}) ⟶ C)).obj (op ⦋0⦌) :=
    ⟨SSet.stdSimplex.obj₀Equiv.symm 0, by simp⟩
  have hA : Subcomplex.range (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≤ smallModelStage M 0 :=
    (le_iSup (fun y : C _⦋0⦌ => Subcomplex.range (SSet.const y :
      (Δ[0] : SSet.{u}) ⟶ C)) x).trans le_sup_left
  exact ((hA.trans (smallModelStage_mono M (Nat.zero_le n))) _ h₀)

private theorem factorAlongMono {T X Y : SSet.{u}} (f : T ⟶ Y) (m : X ⟶ Y) [Mono m]
    (h : ∀ d (t : T.obj d), ∃ x : X.obj d, m.app d x = f.app d t) :
    ∃ g : T ⟶ X, g ≫ m = f := by
  classical
  let g : T ⟶ X :=
    { app := fun d => ↾fun t => (h d t).choose
      naturality := fun d e α => by
        ext t
        let : Mono (m.app e) := (NatTrans.mono_iff_mono_app m).mp inferInstance e
        apply CategoryTheory.injective_of_mono (m.app e)
        change m.app e (h e (T.map α t)).choose = m.app e (X.map α (h d t).choose)
        rw [(h e (T.map α t)).choose_spec, NatTrans.naturality_apply f α,
          NatTrans.naturality_apply m α, (h d t).choose_spec] }
  exact ⟨g, by ext d t; exact (h d t).choose_spec⟩

set_option backward.isDefEq.respectTransparency false in
private theorem mappingSimplexInStage
    (M : ∀ x y : C _⦋0⦌, MappingModel.{v} (rightMappingSpace x y))
    {n : ℕ} (x y : (smallModelUnion M).toSSet _⦋0⦌)
    (f : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y) :
    ∃ k : ℕ,
      ∃ g : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace
        (⟨x.val, allVerticesInStage M k x.val⟩ : (smallModelStage M k).toSSet _⦋0⦌)
        (⟨y.val, allVerticesInStage M k y.val⟩ : (smallModelStage M k).toSSet _⦋0⦌),
        g ≫ rightMappingSpaceMap (smallModelStage M k).ι _ _ =
          f ≫ rightMappingSpaceMap (smallModelUnion M).ι x y := by
  let a := (rightMappingSpaceHomEquiv _ x y f).val
  let : (simplicialJoin (Δ[n] : SSet.{u}) Δ[0]).Finite :=
    SSet.finite_of_iso (simplicialJoinStdIso n 0).symm
  obtain ⟨k, g, hg⟩ := finiteFactorsThroughUnion M a
  refine ⟨k, rightMapLift (smallModelStage M k) _ _ _ ?_⟩
  calc
    _ = Subcomplex.range (a ≫ (smallModelUnion M).ι) :=
      congrArg Subcomplex.range (rightMappingSpaceMap_homEquiv (smallModelUnion M).ι x y f)
    _ = Subcomplex.range (g ≫ (smallModelStage M k).ι) := by
      rw [← hg, Category.assoc, Subcomplex.homOfLE_ι]
    _ ≤ _ := by
      intro d z hz
      obtain ⟨t, rfl⟩ := hz
      exact (g.app d t).property

set_option backward.isDefEq.respectTransparency false in
private theorem modelHomotopyInUnion
    (M : ∀ x y : C _⦋0⦌, MappingModel.{v} (rightMappingSpace x y))
    (x y : (smallModelUnion M).toSSet _⦋0⦌) :
    ∃ H : rightMappingSpace x y ⊗ (Δ[1] : SSet.{u}) ⟶ rightMappingSpace x y,
      H ≫ rightMappingSpaceMap (smallModelUnion M).ι x y = modelHomotopy x y (M x.val y.val) := by
  let q := rightMappingSpaceMap (smallModelUnion M).ι x y
  let : Mono q := rightMapMono _ _ _
  refine factorAlongMono _ q ?_
  intro d
  rcases d with ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    rintro ⟨t, e⟩
    let f : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y := SSet.yonedaEquiv.symm t
    obtain ⟨k, g, hg⟩ := mappingSimplexInStage M x y f
    let a : (smallModelStage M k).toSSet _⦋0⦌ := ⟨x.val, allVerticesInStage M k x.val⟩
    let b : (smallModelStage M k).toSSet _⦋0⦌ := ⟨y.val, allVerticesInStage M k y.val⟩
    let qk := rightMappingSpaceMap (smallModelStage M k).ι a b
    have h : Subcomplex.range (rightMappingSpaceHomEquiv _ x.val y.val
          (modelHomotopy a b (M x.val y.val))).val ≤ smallModelUnion M :=
      (le_iSup (fun ab : (smallModelStage M k).toSSet _⦋0⦌ ×
        (smallModelStage M k).toSSet _⦋0⦌ => homotopyRange ab.1 ab.2 (M ab.1.val ab.2.val))
        (a, b)).trans ((le_sup_right.trans le_sup_right).trans
          (le_iSup (smallModelStage M) (k + 1)))
    obtain ⟨L, hL⟩ := rightMapLift (smallModelUnion M) x y _ h
    refine ⟨L.app (op ⦋n⦌) (SSet.yonedaEquiv g, e), ?_⟩
    have atPair := congrArg (fun j : (rightMappingSpace a b ⊗ (Δ[1] : SSet.{u})) ⟶
      rightMappingSpace x.val y.val => j.app (op ⦋n⦌) (SSet.yonedaEquiv g, e)) hL
    have hg' : g ≫ qk = f ≫ q := hg
    have atSimplex := congrArg SSet.yonedaEquiv hg'
    change q.app (op ⦋n⦌) (L.app (op ⦋n⦌) (SSet.yonedaEquiv g, e)) =
      (M x.val y.val).rightHomotopy.h.app (op ⦋n⦌) (q.app (op ⦋n⦌) t, e)
    change _ = (M x.val y.val).rightHomotopy.h.app (op ⦋n⦌)
      (qk.app (op ⦋n⦌) (SSet.yonedaEquiv g), e) at atPair
    change q.app (op ⦋n⦌) (L.app (op ⦋n⦌) (SSet.yonedaEquiv g, e)) =
      (M x.val y.val).rightHomotopy.h.app (op ⦋n⦌)
        (qk.app (op ⦋n⦌) (SSet.yonedaEquiv g), e) at atPair
    have ev : qk.app (op ⦋n⦌) (SSet.yonedaEquiv g) = q.app (op ⦋n⦌) t := by
      simp only [SSet.yonedaEquiv_comp, f, Equiv.apply_symm_apply] at atSimplex
      exact atSimplex
    exact atPair.trans (congrArg (fun s =>
      (M x.val y.val).rightHomotopy.h.app (op ⦋n⦌) (s, e)) ev)

set_option backward.isDefEq.respectTransparency false in
private theorem rightMappingUnionHasInverse
    (M : ∀ x y : C _⦋0⦌, MappingModel.{v} (rightMappingSpace x y))
    (x y : (smallModelUnion M).toSSet _⦋0⦌) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap (smallModelUnion M).ι x y) := by
  let model := M x.val y.val
  let q := rightMappingSpaceMap (smallModelUnion M).ι x y
  let : Mono q := rightMapMono _ _ _
  have hrange : modelRange model ≤ smallModelUnion M :=
    (le_iSup (fun xy : C _⦋0⦌ × C _⦋0⦌ => modelRange (M xy.1 xy.2)) (x.val, y.val)).trans
      (le_sup_right.trans (le_iSup (smallModelStage M) 0))
  obtain ⟨a, ha⟩ := rightMapLift (smallModelUnion M) x y model.inclusion hrange
  obtain ⟨H, hH⟩ := modelHomotopyInUnion M x y
  refine ⟨model.retraction ≫ a, ⟨?_⟩, ⟨?_⟩⟩
  · refine { h := H, h₀ := ?_, h₁ := ?_, rel := ?_ }
    · apply (cancel_mono q).1
      change (ι₀ ≫ H) ≫ q = (q ≫ model.retraction ≫ a) ≫ q
      rw [Category.assoc, hH, modelHomotopy, ι₀_comp_assoc]
      change q ≫ ι₀ ≫ model.rightHomotopy.h = _
      calc
        _ = q ≫ model.retraction ≫ model.inclusion :=
          congrArg (q ≫ ·) model.rightHomotopy.h₀
        _ = (q ≫ model.retraction ≫ a) ≫ q := by
          rw [Category.assoc, Category.assoc, ha]
    · apply (cancel_mono q).1
      change (ι₁ ≫ H) ≫ q = (𝟙 _) ≫ q
      rw [Category.assoc, hH, modelHomotopy, ι₁_comp_assoc]
      change q ≫ ι₁ ≫ model.rightHomotopy.h = _
      calc
        _ = q ≫ 𝟙 _ := congrArg (q ≫ ·) model.rightHomotopy.h₁
        _ = _ := by rw [Category.comp_id, Category.id_comp]
    · apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      rintro ⟨z, _⟩
      exact z.property.elim
  · rw [Category.assoc, ha]
    exact model.rightHomotopy

private theorem homotopyInverseOfIsoSquare {A A' B B' : SSet.{u}}
    [A.KanComplex] [A'.KanComplex] [B.KanComplex] [B'.KanComplex]
    (f : A ⟶ B) (g : A' ⟶ B') (a : A ≅ A') (b : B ≅ B')
    (h : f ≫ b.hom = a.hom ≫ g) (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse g := by
  let K := toKanHomotopyCategory.{u}
  let : IsIso (K.map f) := (isIso_toKanHomotopyCategory_map_iff_of_kan f).2 hf
  have hh : K.map f ≫ K.map b.hom = K.map a.hom ≫ K.map g := by
    simpa only [Functor.map_comp] using congrArg (fun j => K.map j) h
  have : IsIso (K.map a.hom ≫ K.map g) := hh ▸ IsIso.comp_isIso
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan g).1
    (IsIso.of_isIso_comp_left (K.map a.hom) (K.map g))

private theorem rightMappingInverse_iff_shared {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) (x y : X _⦋0⦌) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y) ↔
      HasSimplicialHomotopyInverse (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y) := by
  let x' := f.app (op ⦋0⦌) x
  let y' := f.app (op ⦋0⦌) y
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace x' y').KanComplex := rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x' y').KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let a := rightMappingSpaceIso x y
  let b := rightMappingSpaceIso x' y'
  have h := rightMappingSpaceIso_naturality f x y
  refine ⟨homotopyInverseOfIsoSquare _ _ a b h, homotopyInverseOfIsoSquare _ _ a.symm b.symm ?_⟩
  apply (cancel_mono b.hom).1
  change (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y ≫ b.inv) ≫ b.hom =
    (a.inv ≫ rightMappingSpaceMap f x y) ≫ b.hom
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change _ = a.inv ≫ (rightMappingSpaceMap f x y ≫ (rightMappingSpaceIso _ _).hom)
  rw [h]
  exact (Iso.inv_hom_id_assoc a _).symm

private theorem essentiallySmall_of_smallVertices [Small.{v} (C _⦋0⦌)]
    (h : ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{v} (rightMappingSpace x y)) :
    IsEssentiallySmallQuasicategory.{v} C := by
  let M (x y : C _⦋0⦌) : MappingModel.{v} (rightMappingSpace x y) :=
    @chooseModel _ (rightMappingSpace_kanComplex x y) (h x y)
  let A := smallModelUnion M
  let := quasicategory_smallModelUnion M
  refine ⟨A.toSSet, smallSubcomplexUnion _ (smallModelStage_small M), inferInstance, A.ι, ?_⟩
  apply (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).2
  refine ⟨⟨fun z => ?_⟩, fun x y =>
    (rightMappingInverse_iff_shared A.ι x y).1 (rightMappingUnionHasInverse M x y)⟩
  let x : C _⦋0⦌ := HomotopyCategory.objEquiv z
  let a : A.toSSet _⦋0⦌ := ⟨x, (le_iSup (smallModelStage M) 0) _ (allVerticesInStage M 0 x)⟩
  refine ⟨HomotopyCategory.mk a, ⟨eqToIso ?_⟩⟩
  change HomotopyCategory.mk x = z
  exact HomotopyCategory.objEquiv.symm_apply_apply z

omit [C.Quasicategory] in
private theorem isIso_bookRightMap_full (P : ObjectProperty C.HomotopyCategory)
    (x y : (fullSubcategory C P).toSSet _⦋0⦌) :
    IsIso (rightMappingSpaceMap (fullSubcategory C P).ι x y) := by
  let f := (fullSubcategory C P).ι
  let := isIso_rightMappingSpaceMap_fullSubcategory_ι P x y
  have h := rightMappingSpaceIso_naturality f x y
  let : IsIso (rightMappingSpaceMap f x y ≫ (rightMappingSpaceIso _ _).hom) :=
    h.symm ▸ IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right (rightMappingSpaceMap f x y) (rightMappingSpaceIso _ _).hom

private theorem essentiallySmallSpace_iso {X Y : SSet.{u}} (i : X ≅ Y)
    (h : IsEssentiallySmallSpace.{v} X) : IsEssentiallySmallSpace.{v} Y := by
  obtain ⟨K, hs, hk, f, hf⟩ := h
  exact ⟨K, hs, hk, f ≫ i.hom, simplicialGeometricWeakEquivalences.comp_mem _ _ hf
    (simplicialGeometricWeakEquivalences.of_isIso i.hom)⟩

private theorem essentiallySmall_rightMappingSpace
    (hC : IsEssentiallySmallQuasicategory.{v} C) (x y : C _⦋0⦌) :
    IsEssentiallySmallSpace.{v} (rightMappingSpace x y) := by
  obtain ⟨D, hd, hq, f, hf⟩ := hC
  let : D.Quasicategory := hq
  obtain ⟨g, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have hg := (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, h₂, h₁⟩
  have hg' := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1 hg).2 x y
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  obtain ⟨r, h₃, h₄⟩ := (rightMappingInverse_iff_shared g x y).2 hg'
  exact ⟨_, smallRightMappingSpace hd _ _, inferInstance, r,
    (geometricEquivalence_iff_homotopyInverse r).2
      ⟨rightMappingSpaceMap g x y, h₄, h₃⟩⟩

/-- **HTT Proposition 5.4.1.7.** Smallness of every mapping space is
equivalent to essential smallness of the actual full subcategory on every
small set of vertices. The ambient and small universes are independent. -/
theorem locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall (C : SSet.{u})
    [C.Quasicategory] :
    (∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{v} (rightMappingSpace x y)) ↔
      ∀ S : Set (C _⦋0⦌), Small.{v} S →
        IsEssentiallySmallQuasicategory.{v}
          (fullSubcategory C (fun x => HomotopyCategory.objEquiv x ∈ S)).toSSet := by
  constructor
  · intro h S hs
    let : Small.{v} S := hs
    let P : ObjectProperty C.HomotopyCategory := fun x => HomotopyCategory.objEquiv x ∈ S
    let : Small.{v} ((fullSubcategory C P).toSSet _⦋0⦌) := selectedVertexSmall S
    apply essentiallySmall_of_smallVertices
    intro x y
    let : IsIso (rightMappingSpaceMap (fullSubcategory C P).ι x y) := isIso_bookRightMap_full P x y
    exact essentiallySmallSpace_iso (asIso (rightMappingSpaceMap (fullSubcategory C P).ι x y)).symm
      (h x.val y.val)
  · intro h x y
    let S : Set (C _⦋0⦌) := {x, y}
    let : Finite S := (Set.finite_singleton y).insert x
    let P : ObjectProperty C.HomotopyCategory := fun x => HomotopyCategory.objEquiv x ∈ S
    let hx : (fullSubcategory C P).toSSet _⦋0⦌ := ⟨x, (mem_fullSubcategory_obj_zero P _).2
      (by change x ∈ S; simp [S])⟩
    let hy : (fullSubcategory C P).toSSet _⦋0⦌ := ⟨y, (mem_fullSubcategory_obj_zero P _).2
      (by change y ∈ S; simp [S])⟩
    let e := @asIso _ _ _ _ (rightMappingSpaceMap (fullSubcategory C P).ι hx hy)
      (isIso_bookRightMap_full P hx hy)
    exact essentiallySmallSpace_iso e
      (essentiallySmall_rightMappingSpace (h S inferInstance) hx hy)

end
end HigherToposTheory
