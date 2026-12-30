module

public import HigherToposTheory.Chapter7.WielandSieveComponents

/-! # The orbit-probe indices of a finite-site sieve

The category of elements of the restricted sieve is the opposite of the
category of orbit probes in the sieve. Both descriptions decompose over the
orbit subactions, compatibly with projection to the original orbit category. -/

@[expose] public section

open CategoryTheory Opposite

namespace HigherToposTheory.WielandProfiniteSite.SieveComponents

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime] {X : FiniteSite p} (R : Sieve X)

/-- Splitting the sieve gives the category of elements as a disjoint union over the opposite
orbit category. -/
def branchElementsEquiv :
    (Σ c : Branch p X, (branchPresheaf (p := p) R c).Elements) ≌ (restrictedSieve p R).Elements :=
  sigmaElementsEquiv (branchPresheaf (p := p) R) _ (restrictedSieveIso p R)

/-- The probe arrows appearing in the finite-site sieve, with commuting triangles over `X`. -/
abbrev eligible : ObjectProperty (CostructuredArrow (orbitInclusion p) X) :=
  fun a ↦ R a.hom

abbrev restrictedOver := (eligible R).FullSubcategory

/-- Forget the target arrow and remember the source probe. -/
abbrev restrictedOverProj : restrictedOver R ⥤ WielandObj p :=
  (eligible R).ι ⋙ CostructuredArrow.proj _ _

/-- A restriction in the sieve is a commuting triangle with its direction reversed. -/
def elementsToOverOp : (restrictedSieve p R).Elements ⥤ (restrictedOver R)ᵒᵖ where
  obj a := op ⟨CostructuredArrow.mk a.val.val, a.val.property⟩
  map f := (ObjectProperty.homMk (CostructuredArrow.homMk f.hom.unop
    (congrArg Subtype.val f.map_val))).op

/-- Read a triangle of orbit probes as restriction of a section of the sieve presheaf. -/
def overOpToElements : (restrictedOver R)ᵒᵖ ⥤ (restrictedSieve p R).Elements where
  obj a := (restrictedSieve p R).elementsMk (op a.unop.obj.left) ⟨a.unop.obj.hom, a.unop.property⟩
  map f := ⟨f.unop.hom.left.op, Subtype.ext (CostructuredArrow.w f.unop.hom)⟩

/-- Strict comparison of the two indexing categories. -/
def elementsOverOpIso : Cat.of (restrictedSieve p R).Elements ≅ Cat.of (restrictedOver R)ᵒᵖ where
  hom := (elementsToOverOp R).toCatHom
  inv := (overOpToElements R).toCatHom
  hom_inv_id := by
    change (elementsToOverOp R ⋙ overOpToElements R).toCatHom = (𝟭 _).toCatHom
    apply congrArg Functor.toCatHom
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro A B f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  inv_hom_id := by
    change (overOpToElements R ⋙ elementsToOverOp R).toCatHom = (𝟭 _).toCatHom
    apply congrArg Functor.toCatHom
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro A B f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

/-- The actual opposite comma index splits into the orbit-branch elements. -/
def branchOverOpIso :
    Cat.of (Σ c : Branch p X, (branchPresheaf (p := p) R c).Elements) ≅ Cat.of (restrictedOver R)ᵒᵖ :=
  sigmaElementsIso (branchPresheaf (p := p) R) _ (restrictedSieveIso p R) ≪≫ elementsOverOpIso R

theorem branchOverOpIso_comp_proj :
    (branchOverOpIso R).hom.toFunctor ⋙ (restrictedOverProj R).op =
      sigmaElementsProj (branchPresheaf (p := p) R) := by
  change (branchElementsEquiv R).functor ⋙ Functor.Elements.π (restrictedSieve p R) = _
  exact sigmaElementsEquiv_functor_comp_π (branchPresheaf (p := p) R) _ _

/-- Nerves of the actual branches give a categorical equivalence over the small orbit nerve. -/
theorem branchOverOp_nerve :
    SimplicialMap.IsCategoricalEquivalence (nerveMap (branchOverOpIso R).hom.toFunctor) ∧
    nerveMap (branchOverOpIso R).hom.toFunctor ≫ nerveMap (restrictedOverProj R).op =
      nerveMap (sigmaElementsProj (branchPresheaf (p := p) R)) := by
  have : IsIso (nerveMap (branchOverOpIso R).hom.toFunctor) :=
    (nerveFunctor.mapIso (branchOverOpIso R)).isIso_hom
  refine ⟨SimplicialMap.IsCategoricalEquivalence.of_isIso _, ?_⟩
  exact congrArg nerveMap (branchOverOpIso_comp_proj R)

end
end HigherToposTheory.WielandProfiniteSite.SieveComponents
