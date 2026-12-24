module

public import HigherToposTheory.Chapter3.CatInfinityMappingSpaces
public import HigherToposTheory.Chapter6.EtaleSliceFibration
public import HigherToposTheory.Chapter7.ClosedComplementSubtopos
public import HigherToposTheory.Chapter7.GeometricMorphismClasses
import HigherToposTheory.Chapter2.SubcategoryMappingSpaces
import HigherToposTheory.Chapter2.RightMappingSpaceFibrations
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import all HigherToposTheory.Chapter7.GeometricMorphismClasses

/-!
# Mapping spaces of `RTop`

The ∞-category `RTop` of
[HTT Definition 6.3.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=619) is the subcomplex
`rTop` of the ∞-category `largeCatInfinity` of large ∞-categories, whose vertices are the ∞-topoi
and whose edges are the direct images of geometric morphisms. Here we compute its mapping spaces.

- `mem_rTop_of_edges`: a simplex of `largeCatInfinity` lies in `rTop` as soon as its edges do.
- `edge_mem_rTop_iff`: an edge between ∞-topoi lies in `rTop` if and only if its functor is the
  direct image of a geometric morphism.
- `exists_equivalence_geometricMorphismCore_rightMappingSpace`: the right mapping space
  `Hom^R(X, Y)` of `rTop` is equivalent to the largest Kan complex in `Fun_*(X, Y)`. A geometric
  morphism goes to the edge which it defines.

`Fun_*(X, Y)` is the full subcategory `ClosedComplementSubtopos.geometricMorphisms X Y` of
`Fun(X, Y)`. The equivalence is stated for each pair of objects. Its naturality, and the comparison
with the inverse images, are not stated here.

For the proof, `Hom^R(X, Y)` is the full subcomplex of the mapping space of `largeCatInfinity` on
the edges of `rTop` (`range_rightMappingSpaceMap_ι`). So it is the base change of the equivalence
`catInfinity.coreToRightMappingSpace` along a Kan fibration.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open HigherToposTheory.ClosedComplementSubtopos (IsGeometricMorphism geometricMorphisms)
open HigherToposTheory.EtaleSliceFibration (IsRightGeometricMorphism)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.ProperGeometricMorphisms

noncomputable section

/-- For ∞-topoi `X` and `Y`, a functor is a vertex of `Fun_*(X, Y)` if and only if it is the direct
image of a geometric morphism. -/
theorem mem_geometricMorphisms_iff {X Y : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hY : IsInfinityTopos.{u, u + 1} Y) (f : X ⟶ Y) :
    functionSpaceVertexEquiv X Y f ∈ (geometricMorphisms X Y).obj (op ⦋0⦌) ↔
      IsRightGeometricMorphism.{u, u + 1} f := by
  rw [geometricMorphisms, mem_fullSubcategory_obj_zero]
  change IsGeometricMorphism
    ((functionSpaceVertexEquiv X Y).symm (functionSpaceVertexEquiv X Y f)) ↔ _
  rw [Equiv.symm_apply_apply]
  constructor
  · rintro ⟨g, hadj, hlex⟩
    exact ⟨⟨hX, hY, f, g, hadj, hlex⟩, rfl⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.inverseImage, φ.adjunction, φ.leftExact⟩

/-- The largest Kan complex in `Fun_*(X, Y)`. Its vertices are the direct images of geometric
morphisms, and its edges are their equivalences. -/
@[expose] def geometricMorphismCore (X Y : SSet.{u + 1}) : SSet.{u + 1} :=
  (equivalenceCore (geometricMorphisms X Y : SSet.{u + 1}) : SSet.{u + 1})

/-- The direct image of a geometric morphism as a vertex of `geometricMorphismCore`. -/
def geometricMorphismCoreVertex {X Y : SSet.{u + 1}} (φ : GeometricMorphism.{u, u + 1} X Y) :
    (geometricMorphismCore X Y) _⦋0⦌ :=
  ⟨⟨functionSpaceVertexEquiv X Y φ.pushforward,
    (mem_geometricMorphisms_iff φ.sourceTopos φ.targetTopos _).2 ⟨φ, rfl⟩⟩,
    vertex_mem_equivalenceCore _⟩

theorem geometricMorphismCoreVertex_val {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) : (geometricMorphismCoreVertex φ).val.val =
      functionSpaceVertexEquiv X Y φ.pushforward := by
  rfl

/-- `RTop` contains a simplex of `Cat∞` as soon as it contains its edges. -/
theorem mem_rTop_of_edges (n : ℕ) (σ : (largeCatInfinity.{u}) _⦋n⦌)
    (h : ∀ α : ⦋1⦌ ⟶ ⦋n⦌, (largeCatInfinity.{u}).map α.op σ ∈ rTop.{u}.obj (op ⦋1⦌)) :
    σ ∈ rTop.{u}.obj (op ⦋n⦌) := by
  refine ⟨fun i ↦ ?_, fun α ↦ ?_⟩
  · have hi := (h (SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).1 0
    rw [← Functor.map_comp_apply, ← op_comp] at hi
    exact hi
  · have hα := (h α).2 (𝟙 _)
    rw [← Functor.map_comp_apply, ← op_comp, Category.id_comp] at hα
    exact hα

/-- An edge of `Cat∞` between ∞-topoi lies in `RTop` if and only if its functor is the direct image
of a geometric morphism. -/
theorem edge_mem_rTop_iff {v w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v.1 w.1) :
    e.edge ∈ rTop.{u}.obj (op ⦋1⦌) ↔
      IsRightGeometricMorphism.{u, u + 1} (catInfinity.edgeToFunctor.{u + 1} e) := by
  constructor
  · intro h
    exact exists_geometricMorphism_edgePushforward (v := v) (w := w)
      (Edge.mk ⟨e.edge, h⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq))
  · rintro ⟨φ, hφ⟩
    obtain ⟨e', he'⟩ := exists_edgePushforward_eq φ
    have h : e'.map rTop.{u}.ι = e := (catInfinity.edgeToFunctor_bijective _ _).1 (he'.trans hφ)
    rw [← h]
    exact e'.edge.property

/-- A square of monomorphisms `i` and `j` over `f : B ⟶ D` is a pullback if the preimage of the
range of `j` is the range of `i`. -/
private theorem isPullback_of_range {A B C D : SSet.{u}} (i : A ⟶ B) (j : C ⟶ D) (f : B ⟶ D)
    [Mono i] [Mono j] (h : ∀ n (x : B.obj n),
      f.app n x ∈ (Subcomplex.range j).obj n ↔ x ∈ (Subcomplex.range i).obj n) :
    ∃ c : A ⟶ C, IsPullback i c f j := by
  have hc : Subcomplex.range (i ≫ f) ≤ Subcomplex.range j := by
    rintro n _ ⟨a, rfl⟩
    exact (h n _).2 ⟨a, rfl⟩
  have lift {T D E : SSet.{u}} (g : T ⟶ D) (m : E ⟶ D) [Mono m]
      (hg : Subcomplex.range g ≤ Subcomplex.range m) : ∃ l : T ⟶ E, l ≫ m = g := by
    refine ⟨Subcomplex.lift g hg ≫ inv (Subcomplex.toRange m), ?_⟩
    have h : inv (Subcomplex.toRange m) ≫ m = (Subcomplex.range m).ι := by
      rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
    rw [Category.assoc, h, Subcomplex.lift_ι]
  obtain ⟨c, hc⟩ := lift _ _ hc
  refine ⟨c, ⟨hc.symm⟩, ⟨PullbackCone.isLimitAux' _ fun s ↦ ?_⟩⟩
  have hs : Subcomplex.range s.fst ≤ Subcomplex.range i := by
    rintro n _ ⟨a, rfl⟩
    exact (h n _).1 ⟨s.snd.app n a, (ConcreteCategory.congr_hom (congr_app s.condition n) a).symm⟩
  have hl := (lift _ _ hs).choose_spec
  refine ⟨(lift _ _ hs).choose, hl, ?_, fun hm _ ↦ (cancel_mono i).1 (hm.trans hl.symm)⟩
  apply (cancel_mono j).1
  exact (Category.assoc _ _ _).trans ((congrArg _ hc).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) hl).trans s.condition)))

/-- **Mapping spaces of `RTop`.** For ∞-topoi `X` and `Y`, the largest Kan complex in `Fun_*(X, Y)`
is equivalent to the mapping space from `X` to `Y` in `RTop`. The equivalence sends the direct image
of a geometric morphism to its edge. -/
theorem exists_equivalence_geometricMorphismCore_rightMappingSpace
    (v w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    ∃ c : (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (geometricMorphismCore (vertexCarrier v.1) (vertexCarrier w.1)) ⟶ rightMappingSpace v w,
      HasSimplicialHomotopyInverse c ∧
      ∀ (φ : GeometricMorphism.{u, u + 1} (vertexCarrier v.1) (vertexCarrier w.1)) (e : Edge v w),
        edgePushforward e = φ.pushforward →
          c.app (op ⦋0⦌) (ULift.up (geometricMorphismCoreVertex φ)) =
            (rightMappingSpaceEdgeEquiv v w).symm e := by
  let X := vertexCarrier v.1
  let Y := vertexCarrier w.1
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  have hfun : ((ihom X).obj Y).Quasicategory := quasicategory_ihom _ _
  have hfull : (geometricMorphisms X Y : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let i := L.map (equivalenceCoreMap (geometricMorphisms X Y).ι)
  let f := catInfinity.coreToRightMappingSpace.{u + 1} v.1 w.1
  let j : rightMappingSpace v w ⟶ rightMappingSpace v.1 w.1 :=
    rightMappingSpaceMap rTop.{u}.ι v w
  have hj : Mono j := mono_rightMappingSpaceMap_ι _ _ _
  have hi : Mono i := by
    have : Mono (equivalenceCoreMap (geometricMorphisms X Y).ι) := by
      have : Mono (equivalenceCoreMap (geometricMorphisms X Y).ι ≫
          (equivalenceCore ((ihom X).obj Y)).ι) := by
        rw [equivalenceCoreMap_ι]
        exact mono_comp _ _
      exact mono_of_mono _ (equivalenceCore ((ihom X).obj Y)).ι
    rw [NatTrans.mono_iff_mono_app] at this ⊢
    intro n
    have hn := (mono_iff_injective _).1 (this n)
    exact (mono_iff_injective _).2 fun a b h ↦
      ULift.down_injective (hn (congrArg ULift.down h))
  have hvert (g : X ⟶ Y) : (rightMappingSpaceEdgeEquiv v.1 w.1
      (f.app (op ⦋0⦌) (ULift.up (catInfinity.coreVertex g)))).edge ∈ rTop.{u}.obj (op ⦋1⦌) ↔
        IsRightGeometricMorphism.{u, u + 1} g := by
    obtain ⟨e, rfl⟩ := (catInfinity.edgeToFunctor_bijective.{u + 1} v.1 w.1).2 g
    rw [catInfinity.rightMappingSpaceEdgeEquiv_coreToRightMappingSpace]
    exact edge_mem_rTop_iff e
  have hvert' (x : (equivalenceCore ((ihom X).obj Y) : SSet.{u + 1}) _⦋0⦌) :
      (rightMappingSpaceEdgeEquiv v.1 w.1 (f.app (op ⦋0⦌) (ULift.up x))).edge ∈
        rTop.{u}.obj (op ⦋1⦌) ↔ x.val ∈ (geometricMorphisms X Y).obj (op ⦋0⦌) := by
    obtain ⟨g, hg⟩ := (functionSpaceVertexEquiv X Y).surjective x.val
    obtain rfl : catInfinity.coreVertex g = x := Subtype.ext hg
    exact (hvert g).trans (mem_geometricMorphisms_iff (isInfinityTopos_of_mem_rTop v)
      (isInfinityTopos_of_mem_rTop w) g).symm
  have hmem (n : SimplexCategoryᵒᵖ) (x : (L.obj (equivalenceCore ((ihom X).obj Y) :
      SSet.{u + 1})).obj n) :
      f.app n x ∈ (Subcomplex.range j).obj n ↔ x ∈ (Subcomplex.range i).obj n := by
    have h₁ : f.app n x ∈ (Subcomplex.range j).obj n ↔
        x.down.val ∈ (geometricMorphisms X Y).obj n := by
      have hr : Subcomplex.range j = _ := range_rightMappingSpaceMap_ι _ mem_rTop_of_edges v w
      rw [hr]
      refine forall_congr' fun α ↦ ?_
      refine Iff.trans ?_ ((hvert' ((equivalenceCore ((ihom X).obj Y) :
        SSet.{u + 1}).map α.op x.down)).trans (mem_fullSubcategory_obj_zero _ _))
      exact iff_of_eq (congrArg (fun y ↦ (rightMappingSpaceEdgeEquiv v.1 w.1 y).edge ∈
        rTop.{u}.obj (op ⦋1⦌)) (NatTrans.naturality_apply f α.op x).symm)
    rw [h₁]
    constructor
    · intro h
      refine ⟨ULift.up ⟨⟨x.down.val, h⟩, fun θ ↦ ?_⟩, rfl⟩
      refine (isIso_homMk_iff_nonempty_invStruct _).1 ?_
      refine SliceClassification.isIso_homMk_of_fullSubcategory_ι ⟨_, rfl⟩ _ ?_
      exact (isIso_homMk_iff_nonempty_invStruct _).2 (x.down.property θ)
    · rintro ⟨y, rfl⟩
      exact y.down.val.property
  obtain ⟨c, hc⟩ := isPullback_of_range i j f hmem
  change ∃ c : L.obj (equivalenceCore (geometricMorphisms X Y : SSet.{u + 1}) : SSet.{u + 1}) ⟶
    rightMappingSpace v w, HasSimplicialHomotopyInverse c ∧ _
  refine ⟨c, ?_, fun φ e he ↦ ?_⟩
  · have := hfull
    have := equivalenceCore_kanComplex ((ihom X).obj Y)
    have : (L.obj (equivalenceCore ((ihom X).obj Y) : SSet.{u + 1})).KanComplex := inferInstance
    have : (rightMappingSpace v.1 w.1).KanComplex := rightMappingSpace_kanComplex _ _
    have : (rightMappingSpace v w).KanComplex := rightMappingSpace_kanComplex _ _
    have := innerFibration_rTop_ι.{u}
    have : HomotopicalAlgebra.Fibration j := fibration_rightMappingSpaceMap _ _ _
    have h :=
      LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_pullback_snd_of_fibration
      f j (catInfinity.hasSimplicialHomotopyInverse_coreToRightMappingSpace.{u + 1} v.1 w.1)
    have := equivalenceCore_kanComplex (geometricMorphisms X Y : SSet.{u + 1})
    have : (L.obj (equivalenceCore (geometricMorphisms X Y : SSet.{u + 1}) :
      SSet.{u + 1})).KanComplex := inferInstance
    have : (pullback f j).KanComplex :=
      have : HomotopicalAlgebra.Fibration hc.isoPullback.inv :=
        (HomotopicalAlgebra.fibration_iff _).2 (MorphismProperty.of_isIso _ _)
      HomotopicalAlgebra.isFibrant_of_fibration hc.isoPullback.inv
    rw [← categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan] at h ⊢
    rw [← hc.isoPullback_hom_snd]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) h
  · apply (rightMappingSpaceEdgeEquiv v w).injective
    rw [Equiv.apply_symm_apply]
    apply (Edge.ext_iff).2
    apply Subtype.ext
    refine (rightMappingSpaceEdgeEquiv_map rTop.{u}.ι v w _).symm.trans ?_
    let x : (L.obj (equivalenceCore (geometricMorphisms X Y : SSet.{u + 1}) :
      SSet.{u + 1})) _⦋0⦌ := ULift.up (geometricMorphismCoreVertex φ)
    have h := ConcreteCategory.congr_hom (congr_app hc.w (op ⦋0⦌)) x
    refine (congrArg (fun x ↦ (rightMappingSpaceEdgeEquiv v.1 w.1 x).edge) h.symm).trans ?_
    have h' := catInfinity.rightMappingSpaceEdgeEquiv_coreToRightMappingSpace.{u + 1}
      (e.map rTop.{u}.ι)
    refine Eq.trans ?_ (congrArg Edge.edge h')
    refine congrArg (fun x ↦ (rightMappingSpaceEdgeEquiv v.1 w.1 (f.app (op ⦋0⦌) x)).edge) ?_
    exact congrArg (fun g ↦ ULift.up (catInfinity.coreVertex g)) he.symm

end

end HigherToposTheory.ProperGeometricMorphisms
