module

public import HigherToposTheory.Chapter1.ReedyCategory
public import Mathlib.CategoryTheory.Skeletal

/-!
# Reedy structures and skeletal equivalences

[HTT Warning A.2.9.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=853) states that a
category equivalent to a Reedy category admits a Reedy structure exactly when it is skeletal.
The transported distinguished classes are the inverse images under the equivalence functor.
-/

public section

namespace HigherToposTheory

open CategoryTheory

universe u v u' v'

variable {D : Type u} [Category.{v} D] {J : Type u'} [Category.{v'} J]

/-- A fully faithful functor preserves and reflects the unique diagonal of each
square between maps in its image. -/
theorem hasUniqueLiftingProperty_map_iff {F : D ⥤ J} (hF : F.FullyFaithful)
    {A B X Y : D} (i : A ⟶ B) (p : X ⟶ Y) :
    HasUniqueLiftingProperty (F.map i) (F.map p) ↔ HasUniqueLiftingProperty i p := by
  simp only [hasUniqueLiftingProperty_iff]
  have diagonals (f : A ⟶ X) (g : B ⟶ Y) :
      (∃! d : B ⟶ X, i ≫ d = f ∧ d ≫ p = g) ↔
        ∃! d : F.obj B ⟶ F.obj X, F.map i ≫ d = F.map f ∧ d ≫ F.map p = F.map g := by
    apply hF.homEquiv.existsUnique_congr
    intro d
    change (i ≫ d = f ∧ d ≫ p = g) ↔
      F.map i ≫ F.map d = F.map f ∧ F.map d ≫ F.map p = F.map g
    rw [← F.map_comp, ← F.map_comp]
    exact and_congr ⟨congrArg F.map, hF.map_injective⟩ ⟨congrArg F.map, hF.map_injective⟩
  constructor
  · intro h f g sq
    exact (diagonals f g).mpr (h (sq.map F))
  · intro h f g sq
    obtain ⟨f', rfl⟩ := hF.map_surjective f
    obtain ⟨g', rfl⟩ := hF.map_surjective g
    have sq' : CommSq f' i p g' := ⟨hF.map_injective (by simpa only [F.map_comp] using sq.w)⟩
    exact (diagonals f' g').mp (h sq')

/-- A fully faithful functor surjective on objects pulls back an orthogonal factorization
system. An original factorization can be lifted with its middle object and both legs. -/
theorem IsOrthogonalFactorizationSystem.inverseImage {left right : MorphismProperty J}
    (h : IsOrthogonalFactorizationSystem left right) {F : D ⥤ J} (hF : F.FullyFaithful)
    (hobj : Function.Surjective F.obj) :
    IsOrthogonalFactorizationSystem (left.inverseImage F) (right.inverseImage F) where
  hasFactorization := {
    nonempty_mapFactorizationData f := by
      obtain ⟨⟨Z, i, p, fac, hi, hp⟩⟩ := h.hasFactorization.nonempty_mapFactorizationData (F.map f)
      obtain ⟨Z', rfl⟩ := hobj Z
      refine ⟨⟨Z', hF.preimage i, hF.preimage p, ?_, ?_, ?_⟩⟩
      · apply hF.map_injective
        simpa only [F.map_comp, hF.map_preimage] using fac
      · simpa only [MorphismProperty.inverseImage_iff, hF.map_preimage] using hi
      · simpa only [MorphismProperty.inverseImage_iff, hF.map_preimage] using hp }
  left_iff i := by
    change left (F.map i) ↔ _
    rw [h.left_iff]
    constructor
    · intro hi X Y p hp
      exact (hasUniqueLiftingProperty_map_iff hF i p).mp (hi (F.map p) hp)
    · intro hi X Y p hp
      obtain ⟨X', rfl⟩ := hobj X
      obtain ⟨Y', rfl⟩ := hobj Y
      obtain ⟨p', rfl⟩ := hF.map_surjective p
      exact (hasUniqueLiftingProperty_map_iff hF i p').mpr (hi p' hp)
  right_iff p := by
    change right (F.map p) ↔ _
    rw [h.right_iff]
    constructor
    · intro hp A B i hi
      exact (hasUniqueLiftingProperty_map_iff hF i p).mp (hp (F.map i) hi)
    · intro hp A B i hi
      obtain ⟨A', rfl⟩ := hobj A
      obtain ⟨B', rfl⟩ := hobj B
      obtain ⟨i', rfl⟩ := hF.map_surjective i
      exact (hasUniqueLiftingProperty_map_iff hF i' p).mpr (hp i' hi)

/-- For a fully faithful functor injective on objects, the strict Reedy steps of the
inverse-image classes are exactly the strict steps between the original images. -/
theorem reedyStep_inverseImage_iff {left right : MorphismProperty J}
    {F : D ⥤ J} (hF : F.FullyFaithful) (hobj : Function.Injective F.obj) {X Y : D} :
    reedyStep (left.inverseImage F) (right.inverseImage F) X Y ↔
      reedyStep left right (F.obj X) (F.obj Y) := by
  rw [reedyStep_iff, reedyStep_iff]
  constructor
  · rintro ⟨hne, ⟨f, hf⟩ | ⟨g, hg⟩⟩
    · exact ⟨fun h ↦ hne (hobj h), Or.inl ⟨F.map f, hf⟩⟩
    · exact ⟨fun h ↦ hne (hobj h), Or.inr ⟨F.map g, hg⟩⟩
  · rintro ⟨hne, ⟨f, hf⟩ | ⟨g, hg⟩⟩
    · obtain ⟨f', rfl⟩ := hF.map_surjective f
      exact ⟨fun h ↦ hne (congrArg F.obj h), Or.inl ⟨f', hf⟩⟩
    · obtain ⟨g', rfl⟩ := hF.map_surjective g
      exact ⟨fun h ↦ hne (congrArg F.obj h), Or.inr ⟨g', hg⟩⟩

/-- The condition on isomorphisms of a Book Reedy structure implies skeletality. -/
theorem ReedyCategory.skeletal (r : ReedyCategory J) : Skeletal J := by
  rintro X Y ⟨e⟩
  obtain ⟨h, _⟩ := r.iso_eqToHom e.hom
  exact h

/-- An equivalence from a skeletal category to a Book Reedy category pulls the original
Reedy structure back along its functor. -/
@[expose, simps left right]
def ReedyCategory.ofSkeletalEquivalence (r : ReedyCategory J) (e : D ≌ J)
    (hD : Skeletal D) : ReedyCategory D where
  left := r.left.inverseImage e.functor
  right := r.right.inverseImage e.functor
  factorizationSystem :=
    r.factorizationSystem.inverseImage e.fullyFaithfulFunctor
      (fun Z ↦ ⟨e.inverse.obj Z, r.skeletal ⟨e.counitIso.app Z⟩⟩)
  iso_eqToHom {X Y} f [IsIso f] := by
    obtain rfl := hD ⟨asIso f⟩
    obtain ⟨h, hf⟩ := r.iso_eqToHom (e.functor.map f)
    refine ⟨rfl, e.fullyFaithfulFunctor.map_injective ?_⟩
    simpa using hf
  wellFounded_step := by
    have hobj : Function.Injective e.functor.obj := by
      intro X Y hEq
      exact hD ⟨e.fullyFaithfulFunctor.preimageIso (eqToIso hEq)⟩
    apply Subrelation.wf _ (InvImage.wf e.functor.obj r.wellFounded_step)
    intro X Y h
    exact (reedyStep_inverseImage_iff e.fullyFaithfulFunctor hobj).mp h

/-- Among categories equivalent to a Book Reedy category, exactly the skeletal ones
admit a Book Reedy structure. -/
theorem nonempty_reedyCategory_iff_skeletal (r : ReedyCategory J) (e : D ≌ J) :
    Nonempty (ReedyCategory D) ↔ Skeletal D :=
  ⟨fun ⟨r'⟩ ↦ r'.skeletal, fun hD ↦ ⟨r.ofSkeletalEquivalence e hD⟩⟩

end HigherToposTheory
