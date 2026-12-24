module

public import HigherToposTheory.Chapter1.StrictOvercategory
public import HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import all HigherToposTheory.Chapter1.TopologicalCategories

/-!
# The equivalence core of a topological category

[HTT Remark 1.2.5.4, April 2017, printed p. 36]
(https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=54). The original equivalence
subset has its ordinary subspace topology. Its compact generation represents
continuous maps into that subspace from objects of the enriching category CG.
The identities and composition are restrictions of the original enriched maps.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory
open scoped MonoidalCategory Topology

universe u v

namespace HigherToposTheory

noncomputable section

local notation "CG" => CompactlyGeneratedWeakHausdorff

/-- The continuous map underlying a morphism in CGWH. -/
abbrev cgUnderlyingMap {A B : CompactlyGeneratedWeakHausdorff.{u}} (f : A ⟶ B) : C(A.obj, B.obj) :=
  ConcreteCategory.hom f.hom

/-- Morphisms in CGWH are determined by their values on points. -/
theorem cgHom_ext {A B : CompactlyGeneratedWeakHausdorff.{u}} {f g : A ⟶ B}
    (h : ∀ a, cgUnderlyingMap f a = cgUnderlyingMap g a) : f = g := by
  apply ObjectProperty.hom_ext
  apply ConcreteCategory.hom_ext
  exact h

@[simp] theorem cgUnderlyingMap_comp {A B D : CompactlyGeneratedWeakHausdorff.{u}}
    (f : A ⟶ B) (g : B ⟶ D) (a : A.obj) :
    cgUnderlyingMap (f ≫ g) a = cgUnderlyingMap g (cgUnderlyingMap f a) := rfl

open CartesianMonoidalCategory

/-- Tensor morphisms act pointwise on both coordinates of the CGWH product. -/
theorem cgUnderlyingMap_tensorHom {A B A' B' : CompactlyGeneratedWeakHausdorff.{u}}
    (f : A ⟶ A') (g : B ⟶ B') (a : (A ⊗ B).obj) :
    cgUnderlyingMap (f ⊗ₘ g) a = (cgUnderlyingMap f a.1, cgUnderlyingMap g a.2) :=
  Prod.ext (congrArg (fun k ↦ cgUnderlyingMap k a) (tensorHom_fst f g))
    (congrArg (fun k ↦ cgUnderlyingMap k a) (tensorHom_snd f g))

/-- The subspace in CGWH is the compact generation of the ordinary subspace. -/
@[expose] def cgSubspace (X : CompactlyGeneratedWeakHausdorff.{u}) (S : Set X.obj) :
    CompactlyGeneratedWeakHausdorff.{u} :=
  let Q : CompactlyGenerated.{u, u} :=
    { toTop := @TopCat.of S (TopologicalSpace.compactlyGenerated.{u} S)
      is_compactly_generated := compactGeneration_isCompactlyGenerated S }
  ObjectProperty.FullSubcategory.mk Q (X.property.subspace S).compactlyGenerated

/-- The comparison is the identity on the subset, with the literal ordinary
subspace topology as its codomain. -/
@[expose] def cgSubspaceComparison (X : CompactlyGeneratedWeakHausdorff.{u}) (S : Set X.obj) :
    C((cgSubspace X S).obj, S) :=
  ⟨id, continuous_id_iff_le.2 (compactGeneration_refines S)⟩

/-- Maps from a CGWH object into the refined subspace are exactly continuous
maps into the ordinary subspace, with the same underlying functions. -/
@[expose] def cgSubspaceHomEquiv (A X : CompactlyGeneratedWeakHausdorff.{u}) (S : Set X.obj) :
    (A ⟶ cgSubspace X S) ≃ C(A.obj, S) where
  toFun f := (cgSubspaceComparison X S).comp (cgUnderlyingMap f)
  invFun f := cgHom ⟨f, continuous_into_compactGeneration f⟩
  left_inv _ := cgHom_ext fun _ ↦ rfl
  right_inv _ := ContinuousMap.ext fun _ ↦ rfl

/-- The inclusion is the original subtype inclusion on points. -/
@[expose] def cgSubspaceInclusion (X : CompactlyGeneratedWeakHausdorff.{u}) (S : Set X.obj) :
    cgSubspace X S ⟶ X :=
  let inclusion : C(S, X.obj) := ⟨Subtype.val, continuous_subtype_val⟩
  cgHom (inclusion.comp (cgSubspaceComparison X S))

private def pathIntoCompactGeneration {X : Type u} [TopologicalSpace X] {a b : X}
    (p : Path a b) : @Path X (TopologicalSpace.compactlyGenerated.{u} X) a b := by
  let f : C(ULift.{u} unitInterval, X) := ⟨fun t ↦ p t.down, p.continuous.comp continuous_uliftDown⟩
  have hf : @Continuous (ULift.{u} unitInterval) X inferInstance
      (TopologicalSpace.compactlyGenerated.{u} X) f := continuous_into_compactGeneration f
  have h : @Continuous unitInterval X inferInstance (TopologicalSpace.compactlyGenerated.{u} X)
      (fun t ↦ p t) := @Continuous.comp unitInterval (ULift.{u} unitInterval) X
        inferInstance inferInstance (TopologicalSpace.compactlyGenerated.{u} X)
        ULift.up f hf continuous_uliftUp
  exact @Path.mk X (TopologicalSpace.compactlyGenerated.{u} X) a b
    (@ContinuousMap.mk unitInterval X inferInstance (TopologicalSpace.compactlyGenerated.{u} X)
      (fun t ↦ p t) h) p.source p.target

/-- Compact generation of the subspace preserves the actual paths, in both
directions via the identity function on points. -/
def cgSubspacePathEquiv (X : CompactlyGeneratedWeakHausdorff.{u}) (S : Set X.obj) (a b : S) :
    @Path S (TopologicalSpace.compactlyGenerated.{u} S) a b ≃ Path a b where
  toFun p := @Path.map S S (TopologicalSpace.compactlyGenerated.{u} S) inferInstance a b p id
    (continuous_id_iff_le.2 (compactGeneration_refines S))
  invFun := pathIntoCompactGeneration
  left_inv _ := @Path.ext S (TopologicalSpace.compactlyGenerated.{u} S) a b _ _ rfl
  right_inv _ := Path.ext rfl

@[simp] theorem cgSubspacePathEquiv_symm_apply (X : CompactlyGeneratedWeakHausdorff.{u})
    (S : Set X.obj) {a b : S} (p : Path a b) (t : unitInterval) :
    ((cgSubspacePathEquiv X S a b).symm p) t = p t := by
  unfold cgSubspacePathEquiv pathIntoCompactGeneration
  rfl

/-- The refinement induces the identity on path components of the literal
subspace. This is an equivalence of the quotient types. -/
def cgSubspaceComponentsEquiv (X : CompactlyGeneratedWeakHausdorff.{u}) (S : Set X.obj) :
    @ZerothHomotopy S (TopologicalSpace.compactlyGenerated.{u} S) ≃ ZerothHomotopy S where
  toFun := @ZerothHomotopy.lift S (TopologicalSpace.compactlyGenerated.{u} S) _
    ZerothHomotopy.mk fun {_ _} p ↦ ZerothHomotopy.sound (cgSubspacePathEquiv X S _ _ p)
  invFun := ZerothHomotopy.lift (@ZerothHomotopy.mk S (TopologicalSpace.compactlyGenerated.{u} S))
    fun {_ _} p ↦ @ZerothHomotopy.sound S (TopologicalSpace.compactlyGenerated.{u} S) _ _
      ((cgSubspacePathEquiv X S _ _).symm p)
  left_inv z := by
    obtain ⟨_, rfl⟩ := @ZerothHomotopy.mk_surjective S (TopologicalSpace.compactlyGenerated.{u} S) z
    rfl
  right_inv z := by
    obtain ⟨_, rfl⟩ := ZerothHomotopy.mk_surjective z
    rfl

namespace TopologicalCategory

variable {C : TopologicalCategory.{u, v}}

/-- The literal subset of the original hom space, with its ordinary subspace
topology when regarded as a type. -/
@[expose] def equivalenceSubset (x y : C) : Set (homSpace x y) :=
  {f | IsIso (classOf f)}

/-- The equivalence hom space in the enriching category CGWH. -/
@[expose] def equivalenceHom (x y : C) : CompactlyGeneratedWeakHausdorff.{u} :=
  cgSubspace (x ⟶[CG] y) (equivalenceSubset x y)

/-- The inclusion of an equivalence hom space into its original hom space. -/
@[expose] def equivalenceHomInclusion (x y : C) : equivalenceHom x y ⟶ x ⟶[CG] y :=
  cgSubspaceInclusion (x ⟶[CG] y) (equivalenceSubset x y)

@[simp] theorem equivalenceHomInclusion_apply (x y : C) (p : (equivalenceHom x y).obj) :
    cgUnderlyingMap (equivalenceHomInclusion x y) p = p.val := rfl

theorem composePoints_eq_cgUnderlyingMap {x y z : C} (f : homSpace x y) (g : homSpace y z) :
    composePoints f g = cgUnderlyingMap (eComp CG x y z) (f, g) := by
  unfold composePoints
  rfl

theorem identityPoint_eq_cgUnderlyingMap (x : C) :
    identityPoint x = cgUnderlyingMap (eId CG x) PUnit.unit := by
  unfold identityPoint
  rfl

/-- The original enriched identity with its codomain restricted to equivalences. -/
@[expose] def equivalenceIdentity (x : C) :
    𝟙_ CompactlyGeneratedWeakHausdorff.{u} ⟶ equivalenceHom x x := by
  let e : equivalenceSubset x x := ⟨identityPoint x, by
    change IsIso (classOf (identityPoint x))
    rw [classOf_identityPoint]
    infer_instance⟩
  exact (cgSubspaceHomEquiv _ _ _).symm (ContinuousMap.const _ e)

@[simp] theorem equivalenceIdentity_apply (x : C) (a : (𝟙_ CompactlyGeneratedWeakHausdorff.{u}).obj) :
    (cgUnderlyingMap (equivalenceIdentity x) a).val = cgUnderlyingMap (eId CG x) a := by
  have h : a = PUnit.unit := Subsingleton.elim (α := PUnit.{u + 1}) _ _
  rw [h]
  rfl

/-- The original enriched composition restricted to the equivalence hom spaces. -/
@[expose] def equivalenceComposition (x y z : C) :
    equivalenceHom x y ⊗ equivalenceHom y z ⟶ equivalenceHom x z := by
  let f := (equivalenceHomInclusion x y ⊗ₘ equivalenceHomInclusion y z) ≫ eComp CG x y z
  have hf (p : (equivalenceHom x y ⊗ equivalenceHom y z).obj) :
      cgUnderlyingMap f p ∈ equivalenceSubset x z := by
    change IsIso (classOf (cgUnderlyingMap f p))
    have h : cgUnderlyingMap f p = composePoints p.1.val p.2.val := by
      dsimp only [f]
      erw [cgUnderlyingMap_comp, cgUnderlyingMap_tensorHom,
        equivalenceHomInclusion_apply, equivalenceHomInclusion_apply, composePoints_eq_cgUnderlyingMap]
    rw [h, classOf_composePoints]
    let : IsIso (classOf p.1.val) := p.1.property
    let : IsIso (classOf p.2.val) := p.2.property
    infer_instance
  exact (cgSubspaceHomEquiv _ _ _).symm
    ⟨fun p ↦ ⟨cgUnderlyingMap f p, hf p⟩, (cgUnderlyingMap f).continuous.codRestrict hf⟩

@[simp] theorem equivalenceComposition_apply (x y z : C)
    (p : (equivalenceHom x y ⊗ equivalenceHom y z).obj) :
    (cgUnderlyingMap (equivalenceComposition x y z) p).val = composePoints p.1.val p.2.val := by
  change cgUnderlyingMap ((equivalenceHomInclusion x y ⊗ₘ equivalenceHomInclusion y z) ≫
    eComp CG x y z) p = _
  erw [cgUnderlyingMap_comp, cgUnderlyingMap_tensorHom,
    equivalenceHomInclusion_apply, equivalenceHomInclusion_apply, composePoints_eq_cgUnderlyingMap]

instance (x y : C) : Mono (equivalenceHomInclusion x y) where
  right_cancellation _ _ h := cgHom_ext fun a ↦ Subtype.ext
    (congrArg (fun k ↦ cgUnderlyingMap k a) h)

@[reassoc] theorem equivalenceIdentity_inclusion (x : C) :
    equivalenceIdentity x ≫ equivalenceHomInclusion x x = eId CG x :=
  cgHom_ext (equivalenceIdentity_apply x)

@[reassoc] theorem equivalenceComposition_inclusion (x y z : C) :
    equivalenceComposition x y z ≫ equivalenceHomInclusion x z =
      (equivalenceHomInclusion x y ⊗ₘ equivalenceHomInclusion y z) ≫ eComp CG x y z :=
  cgHom_ext fun _ ↦ rfl

open MonoidalCategory

/-- The topological equivalence core keeps the original objects and restricts
the actual enriched identities and composition to the CGWH subspaces. -/
@[expose] def equivalenceCore (C : TopologicalCategory.{u, v}) : TopologicalCategory.{u, v} where
  Obj := C.Obj
  enrichment :=
    { Hom := equivalenceHom
      id := equivalenceIdentity
      comp := equivalenceComposition
      id_comp := fun x y ↦ by
        apply (cancel_mono (equivalenceHomInclusion x y)).mp
        simp only [Category.assoc, Category.id_comp, equivalenceComposition_inclusion]
        rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
          equivalenceIdentity_inclusion, tensorHom_def', Category.assoc,
          ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]
      comp_id := fun x y ↦ by
        apply (cancel_mono (equivalenceHomInclusion x y)).mp
        simp only [Category.assoc, Category.id_comp, equivalenceComposition_inclusion]
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
          equivalenceIdentity_inclusion, tensorHom_def, Category.assoc,
          ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id]
      assoc := fun w x y z ↦ by
        apply (cancel_mono (equivalenceHomInclusion w z)).mp
        simp only [Category.assoc, equivalenceComposition_inclusion]
        rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.id_comp,
          equivalenceComposition_inclusion, equivalenceComposition_inclusion]
        have hleft := (tensorHom_comp_tensorHom
          (equivalenceHomInclusion w x ⊗ₘ equivalenceHomInclusion x y) (equivalenceHomInclusion y z)
          (eComp CG w x y) (𝟙 (y ⟶[CG] z))).symm
        have hright := (tensorHom_comp_tensorHom (equivalenceHomInclusion w x)
          (equivalenceHomInclusion x y ⊗ₘ equivalenceHomInclusion y z)
          (𝟙 (w ⟶[CG] x)) (eComp CG x y z)).symm
        simp only [Category.comp_id, tensorHom_id] at hleft
        simp only [Category.comp_id, id_tensorHom] at hright
        rw [hleft, hright, Category.assoc, Category.assoc, ← associator_inv_naturality_assoc, e_assoc] }

/-- The enriched inclusion is the identity on the original objects and the
subtype inclusion on every original hom space. -/
@[expose] def equivalenceCoreInclusion (C : TopologicalCategory.{u, v}) :
    EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C.equivalenceCore C where
  obj x := (show C from x)
  map x y := equivalenceHomInclusion (C := C) x y
  map_id x := equivalenceIdentity_inclusion (C := C) x
  map_comp x y z := equivalenceComposition_inclusion (C := C) x y z

/-- A path in the original hom space starting at an equivalence stays in the
literal equivalence subspace. -/
theorem path_mem_equivalenceSubset {x y : C} {f g : homSpace x y} (p : Path f g)
    (hf : f ∈ equivalenceSubset x y) (t : unitInterval) : p t ∈ equivalenceSubset x y := by
  have h : Joined f (p t) :=
    ⟨(p.truncateOfLE t.property.1).cast p.extend_zero.symm (p.extend_extends' t).symm⟩
  change IsIso (classOf f) at hf
  change IsIso (classOf (p t))
  rwa [← (classOf_eq_iff f (p t)).2 h]

/-- Paths between equivalences in the original hom space are paths in the
literal equivalence subspace. The reverse map is the subtype inclusion. -/
theorem joined_equivalenceSubset_iff {x y : C} (f g : equivalenceSubset x y) :
    Joined f g ↔ Joined f.val g.val := by
  constructor
  · intro h
    exact h.map continuous_subtype_val
  · rintro ⟨p⟩
    have hp (t : unitInterval) := path_mem_equivalenceSubset p f.property t
    exact ⟨{ toFun := fun t ↦ ⟨p t, hp t⟩
             continuous_toFun := p.continuous.codRestrict hp
             source' := Subtype.ext p.source
             target' := Subtype.ext p.target }⟩

private def literalComponentMap (x y : C) :
    ZerothHomotopy (equivalenceSubset x y) → {g : toHo x ⟶ toHo y // IsIso g} :=
  ZerothHomotopy.lift (fun f ↦ ⟨classOf f.val, f.property⟩) fun {f g} p ↦
    Subtype.ext ((classOf_eq_iff f.val g.val).2 ((joined_equivalenceSubset_iff f g).1 ⟨p⟩))

private def literalComponentsEquiv (x y : C) :
    ZerothHomotopy (equivalenceSubset x y) ≃ {g : toHo x ⟶ toHo y // IsIso g} := by
  refine Equiv.ofBijective (literalComponentMap x y) ⟨?_, ?_⟩
  · intro a b h
    obtain ⟨f, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨g, rfl⟩ := ZerothHomotopy.mk_surjective b
    have he : classOf f.val = classOf g.val := congrArg Subtype.val h
    exact ZerothHomotopy.sound (((joined_equivalenceSubset_iff f g).2
      ((classOf_eq_iff f.val g.val).1 he)).somePath)
  · intro g
    obtain ⟨f, hf⟩ := ZerothHomotopy.mk_surjective g.val
    have hi : f ∈ equivalenceSubset x y := by
      change IsIso (classOf f)
      rw [show classOf f = g.val from hf]
      exact g.property
    exact ⟨.mk ⟨f, hi⟩, Subtype.ext hf⟩

/-- The path components of the refined equivalence hom space are exactly the
isomorphisms between the original objects in the path-component category. -/
def equivalenceHomComponents (x y : C) :
    ZerothHomotopy (equivalenceHom x y).obj ≃ {g : toHo x ⟶ toHo y // IsIso g} :=
  (cgSubspaceComponentsEquiv (x ⟶[CG] y) (equivalenceSubset x y)).trans (literalComponentsEquiv x y)

@[simp] theorem equivalenceHomComponents_mk (x y : C) (f : (equivalenceHom x y).obj) :
    equivalenceHomComponents x y (ZerothHomotopy.mk f) = ⟨classOf f.val, f.property⟩ := by
  unfold equivalenceHomComponents cgSubspaceComponentsEquiv literalComponentsEquiv literalComponentMap
  rfl

end TopologicalCategory

end

end HigherToposTheory
