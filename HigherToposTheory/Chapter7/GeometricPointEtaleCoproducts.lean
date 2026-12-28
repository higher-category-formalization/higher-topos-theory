module

public import HigherToposTheory.Chapter7.GeometricPointEtaleComponents
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Coproducts of geometric points and their component functions
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped Function

namespace HigherToposTheory.HypercoverInitiality.GeometricPointEtale

universe u
variable (K : Type u) [Field K]

abbrev copies (A : Type u) := fun _ : A ↦ base K

/-- The scheme coproduct indexed by a set, with its actual étale augmentation. -/
def copiesOver (A : Type u) : (base K).Etale :=
  MorphismProperty.Over.mk ⊤ (Sigma.desc fun _ : A ↦ 𝟙 (base K))
    (by
      let : IsZariskiLocalAtSource (@Etale.{u}) :=
        HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
      exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale.{u})
        (fun _ : A ↦ inferInstanceAs (Etale (𝟙 (base K)))))

def copyInclusion {A : Type u} (a : A) : point K ⟶ copiesOver K A :=
  MorphismProperty.Over.homMk (Sigma.ι (copies K A) a)
    (Sigma.ι_comp_desc (fun _ ↦ 𝟙 (base K)) a)

set_option backward.isDefEq.respectTransparency false in
/-- Reindex the actual coproduct of schemes along a function of summands. -/
def copiesMap {A B : Type u} (f : A ⟶ B) : copiesOver K A ⟶ copiesOver K B :=
  MorphismProperty.Over.homMk (Sigma.desc fun a ↦ Sigma.ι (copies K B) (f a)) (by
    apply Sigma.hom_ext
    intro a
    change Sigma.ι (copies K A) a ≫ Sigma.desc (fun b ↦ Sigma.ι (copies K B) (f b)) ≫
      Sigma.desc (fun _ : B ↦ 𝟙 (base K)) =
        Sigma.ι (copies K A) a ≫ Sigma.desc (fun _ : A ↦ 𝟙 (base K))
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc])

theorem copyInclusion_comp {A B : Type u} (f : A ⟶ B) (a : A) :
    copyInclusion K a ≫ copiesMap K f = copyInclusion K (f a) := by
  apply MorphismProperty.Over.Hom.ext
  change Sigma.ι (copies K A) a ≫ Sigma.desc (fun b ↦ Sigma.ι (copies K B) (f b)) =
    Sigma.ι (copies K B) (f a)
  exact Sigma.ι_comp_desc (fun b ↦ Sigma.ι (copies K B) (f b)) a

set_option backward.isDefEq.respectTransparency false in
def copiesFunctor : Type u ⥤ (base K).Etale where
  obj := copiesOver K
  map := copiesMap K
  map_id A := by
    apply MorphismProperty.Over.Hom.ext
    apply Sigma.hom_ext
    intro a
    change Sigma.ι (copies K A) a ≫ Sigma.desc (Sigma.ι (copies K A)) =
      Sigma.ι (copies K A) a ≫ 𝟙 _
    rw [Sigma.ι_comp_desc, Category.comp_id]
  map_comp {A B D} f g := by
    apply MorphismProperty.Over.Hom.ext
    apply Sigma.hom_ext
    intro a
    change Sigma.ι (copies K A) a ≫ Sigma.desc (fun b ↦ Sigma.ι (copies K D) (g (f b))) =
      Sigma.ι (copies K A) a ≫ Sigma.desc (fun b ↦ Sigma.ι (copies K B) (f b)) ≫
        Sigma.desc (fun b ↦ Sigma.ι (copies K D) (g b))
    rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]

/-- A surjective reindexing of the point coproducts is a cover in the actual étale topology. -/
theorem copiesMap_cover {A B : Type u} (f : A ⟶ B) (hf : Function.Surjective f) :
    Sieve.ofArrows (fun _ : Unit ↦ copiesOver K A) (fun _ ↦ copiesMap K f) ∈
      Scheme.smallEtaleTopology (base K) (copiesOver K B) := by
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff (fun _ : Unit ↦ copiesMap K f)).mpr
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  obtain ⟨⟨b, y⟩, rfl⟩ := (sigmaMk (copies K B)).surjective x
  obtain ⟨a, rfl⟩ := hf b
  refine ⟨(), Sigma.ι (copies K A) a y, ?_⟩
  rw [sigmaMk_mk]
  exact congrArg (fun (p : point K ⟶ copiesOver K B) ↦ p.left y) (copyInclusion_comp K f a)

variable [IsSepClosed K]

/-- Connected components and their maps on the actual small étale category. -/
def schemeComponents : (base K).Etale ⥤ Type u where
  obj T := ConnectedComponents T.left
  map g := TypeCat.ofHom g.left.continuous.connectedComponentsMap
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    change ((f ≫ g).left.continuous.connectedComponentsMap (ConnectedComponents.mk x)) =
      g.left.continuous.connectedComponentsMap
        (f.left.continuous.connectedComponentsMap (ConnectedComponents.mk x))
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk,
      Continuous.connectedComponentsMap_mk]
    rfl

/-- The connected components of the actual scheme coproduct are labeled by its copies. -/
def copyLabel (A : Type u) : A ≃ ConnectedComponents (copiesOver K A).left :=
  let e : A ≃ Σ a : A, copies K A a :=
    { toFun := fun a ↦ ⟨a, (default : base K)⟩
      invFun := Sigma.fst
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨a, x⟩ ↦ congrArg (Sigma.mk a)
        (Subsingleton.elim (α := base K) (default : base K) x) }
  e.trans ((sigmaMk (copies K A)).toEquiv.trans (pointComponentEquiv K (copiesOver K A)))

theorem copyLabel_apply {A : Type u} (a : A) :
    copyLabel K A a = chartComponentEquiv K (copiesOver K A) (copyInclusion K a) := by
  change ConnectedComponents.mk (sigmaMk (copies K A) ⟨a, (default : base K)⟩) = _
  rw [sigmaMk_mk]
  rfl

theorem copyLabel_natural {A B : Type u} (f : A ⟶ B) (a : A) :
    copyLabel K B (f a) =
      (copiesMap K f).left.continuous.connectedComponentsMap (copyLabel K A a) := by
  rw [copyLabel_apply, copyLabel_apply, ← chartComponentEquiv_natural, copyInclusion_comp]

/-- Taking components of the actual coproduct schemes recovers the indexing sets functorially. -/
def copyLabelIso : 𝟭 (Type u) ≅ copiesFunctor K ⋙ schemeComponents K :=
  NatIso.ofComponents (fun A ↦ (copyLabel K A).toIso) (fun f ↦ by
    apply ConcreteCategory.hom_ext
    exact copyLabel_natural K f)

/-- An actual étale scheme morphism identifies the two components of the two-copy cover. -/
theorem moving_copyLabels :
    let A := ULift.{u} Bool
    let B := PUnit.{u + 1}
    let f : A ⟶ B := TypeCat.ofHom fun _ ↦ PUnit.unit
    let a := copyLabel K A (ULift.up false)
    let b := copyLabel K A (ULift.up true)
    Sieve.ofArrows (fun _ : Unit ↦ copiesOver K A) (fun _ ↦ copiesMap K f) ∈
        Scheme.smallEtaleTopology (base K) (copiesOver K B) ∧
      a ≠ b ∧
        (schemeComponents K).map (copiesMap K f) a = (schemeComponents K).map (copiesMap K f) b := by
  dsimp only
  refine ⟨copiesMap_cover K _ (fun _ ↦ ⟨ULift.up false, Subsingleton.elim _ _⟩), ?_, ?_⟩
  · intro h
    exact Bool.false_ne_true (congrArg ULift.down ((copyLabel K _).injective h))
  · exact (copyLabel_natural K _ (ULift.up false)).symm.trans
      (copyLabel_natural K _ (ULift.up true))

end HigherToposTheory.HypercoverInitiality.GeometricPointEtale
