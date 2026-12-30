module

public import HigherToposTheory.Chapter1.BousfieldQuillenTransfer
public import Mathlib.CategoryTheory.Localization.Composition
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

/-!
# The homotopy category of a left Bousfield localization

Let `h` be a left Bousfield localization of a model category `A`: a second model structure with
the same cofibrations and more weak equivalences. The identity functor is a Quillen adjunction from
the original structure to the localized one. We describe its two total derived functors.

* The left derived functor `h.leftDerivedIdentity` is the identity on objects and maps of `A`
  (`leftDerivedIdentityIso`). It is a localization functor at the classes of the new weak
  equivalences (`leftDerivedIdentity_isLocalization`).
* The right derived functor `h.rightDerivedIdentity` is fully faithful
  (`rightDerivedIdentityFullyFaithful`). It is the identity on the objects fibrant for the localized
  structure (`rightDerivedIdentityIso`), and these objects form its essential image
  (`rightDerivedIdentity_essImage_iff`).
* The unit of the derived adjunction at `X` is any new weak equivalence from `X` to an object
  fibrant for the localized structure (`exists_derivedUnit_iso`).

So the homotopy category of the localized structure is a reflective localization of the original
one. This is the homotopy-category form of the discussion in
[HTT §A.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923), April 2017, and it is used
for [HTT Remark 1.2.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=54). No enrichment
or properness is assumed.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty

universe u v u' v' u'' v''

namespace HigherToposTheory

section Reflection

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- If a left adjoint is a localization functor, then the counit is an isomorphism, so that the
right adjoint is fully faithful. This is the converse of
`Adjunction.isLocalization_leftAdjoint'`. -/
theorem isIso_counit_of_isLocalization {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (W : MorphismProperty C) [L.IsLocalization W] : IsIso adj.counit := by
  -- The inverse is the transformation induced by the unit on the localization.
  let δ : 𝟭 D ⟶ R ⋙ L := Localization.liftNatTrans L W L (L ⋙ R ⋙ L) _ _
    (Functor.whiskerRight adj.unit L)
  have hδ (X : C) : δ.app (L.obj X) = L.map (adj.unit.app X) := by
    simp [δ, Localization.liftNatTrans_app]
  have h₁ : δ ≫ adj.counit = 𝟙 _ := by
    apply Localization.natTrans_ext L W
    intro X
    rw [NatTrans.comp_app, hδ]
    exact adj.left_triangle_components X
  have h₂ : adj.counit ≫ δ = 𝟙 _ := by
    ext Y
    refine (δ.naturality (adj.counit.app Y)).trans ?_
    change δ.app (L.obj (R.obj Y)) ≫ L.map (R.map (adj.counit.app Y)) = _
    rw [hδ, ← L.map_comp, adj.right_triangle_components]
    exact L.map_id _
  exact ⟨δ, h₂, h₁⟩

end Reflection

/-- Every object of the homotopy category of a model category is represented by a fibrant
object. -/
theorem exists_fibrant_iso {A : Type u} [Category.{v} A] [ModelCategory A]
    (B : (weakEquivalences A).Localization) :
    ∃ Z : A, IsFibrant Z ∧ Nonempty ((weakEquivalences A).Q.obj Z ≅ B) := by
  let Q := (weakEquivalences A).Q
  let i := FibrantObject.HoCat.iResolutionObj (Q.objPreimage B)
  have : IsIso (Q.map i) := Localization.inverts Q (weakEquivalences A) i (mem_weakEquivalences i)
  exact ⟨_, inferInstance, ⟨(asIso (Q.map i)).symm ≪≫ Q.objObjPreimageIso B⟩⟩

noncomputable section

namespace LeftBousfieldLocalization

variable {A : Type u} [Category.{v} A] [original : ModelCategory A]
  (h : LeftBousfieldLocalization A)

/-- The homotopy category of the localized model structure. -/
abbrev LocalHomotopyCategory : Type _ := (modelWeakEquivalences h.model).Localization

/-- The localization functor to the homotopy category of the localized model structure. -/
abbrev toLocal : A ⥤ h.LocalHomotopyCategory := (modelWeakEquivalences h.model).Q

/-- The total left derived functor of the identity. -/
abbrev leftDerivedIdentity : (weakEquivalences A).Localization ⥤ h.LocalHomotopyCategory :=
  @IsQuillenAdjunction.leftDerived A A _ _ original h.model _ _ _ h.identityQuillen

/-- The total right derived functor of the identity. -/
abbrev rightDerivedIdentity : h.LocalHomotopyCategory ⥤ (weakEquivalences A).Localization :=
  @IsQuillenAdjunction.rightDerived A A _ _ original h.model _ _ _ h.identityQuillen

/-- The derived adjunction of the identity Quillen adjunction. -/
abbrev derivedIdentityAdjunction : h.leftDerivedIdentity ⊣ h.rightDerivedIdentity :=
  @IsQuillenAdjunction.derivedAdjunction A A _ _ original h.model _ _ _ h.identityQuillen

/-- The derived identity is the identity on underlying objects. -/
def leftDerivedIdentityIso : (weakEquivalences A).Q ⋙ h.leftDerivedIdentity ≅ h.toLocal := by
  let α := @IsQuillenAdjunction.leftComparison A A _ _ original h.model _ _ _ h.identityQuillen
  let := @IsQuillenAdjunction.isLeftDerivedFunctor A A _ _ original h.model _ _ _
    h.identityQuillen
  have hinverts : (weakEquivalences A).IsInvertedBy ((𝟭 A) ⋙ h.toLocal) := by
    intro U V g hg
    exact Localization.inverts h.toLocal _ g (h.weakEquivalences_le g hg)
  have : IsIso α := Functor.isIso_of_isLeftDerivedFunctor_of_inverts _ _ hinverts
  exact @asIso _ _ _ _ α this ≪≫ Functor.leftUnitor _

/-- The derived identity is a localization functor at the images of the new weak equivalences. -/
instance leftDerivedIdentity_isLocalization : h.leftDerivedIdentity.IsLocalization
    ((modelWeakEquivalences h.model).map (weakEquivalences A).Q) := by
  have : ((weakEquivalences A).Q ⋙ h.leftDerivedIdentity).IsLocalization
      (modelWeakEquivalences h.model) :=
    Functor.IsLocalization.of_iso _ h.leftDerivedIdentityIso.symm
  exact Functor.IsLocalization.of_comp (weakEquivalences A).Q h.leftDerivedIdentity
    (weakEquivalences A) _ (modelWeakEquivalences h.model) h.weakEquivalences_le rfl

/-- The right derived functor is fully faithful. -/
def rightDerivedIdentityFullyFaithful : h.rightDerivedIdentity.FullyFaithful :=
  letI := isIso_counit_of_isLocalization h.derivedIdentityAdjunction
    ((modelWeakEquivalences h.model).map (weakEquivalences A).Q)
  h.derivedIdentityAdjunction.fullyFaithfulROfIsIsoCounit

/-- At an object fibrant for the localized model structure the right derived functor is the
identity on underlying objects. -/
def rightDerivedIdentityIso (Z : A) (hZ : modelIsFibrant h.model Z) :
    (weakEquivalences A).Q.obj Z ≅ h.rightDerivedIdentity.obj (h.toLocal.obj Z) :=
  letI := @IsQuillenAdjunction.isIso_rightComparison A A _ _ original h.model _ _ _
    h.identityQuillen Z hZ
  @asIso _ _ _ _ ((@IsQuillenAdjunction.rightComparison A A _ _ original h.model _ _ _
    h.identityQuillen).app Z) this

/-- The essential image of the right derived functor consists of the objects fibrant for the
localized model structure. -/
theorem rightDerivedIdentity_essImage_iff (X : (weakEquivalences A).Localization) :
    h.rightDerivedIdentity.essImage X ↔
      ∃ Z : A, modelIsFibrant h.model Z ∧ Nonempty ((weakEquivalences A).Q.obj Z ≅ X) := by
  constructor
  · rintro ⟨B, ⟨e⟩⟩
    obtain ⟨Z, hZ, ⟨i⟩⟩ := @exists_fibrant_iso A _ h.model B
    exact ⟨Z, hZ, ⟨h.rightDerivedIdentityIso Z hZ ≪≫ h.rightDerivedIdentity.mapIso i ≪≫ e⟩⟩
  · rintro ⟨Z, hZ, ⟨e⟩⟩
    exact ⟨h.toLocal.obj Z, ⟨(h.rightDerivedIdentityIso Z hZ).symm ≪≫ e⟩⟩

/-- A new weak equivalence `f : X ⟶ Z` whose target is fibrant for the localized model structure
computes the reflection of `X`: up to an isomorphism under `X`, the unit of the derived adjunction
is the class of `f`. -/
theorem exists_derivedUnit_iso {X Z : A} (f : X ⟶ Z) (hf : modelWeakEquivalences h.model f)
    (hZ : modelIsFibrant h.model Z) :
    ∃ e : h.rightDerivedIdentity.obj (h.leftDerivedIdentity.obj ((weakEquivalences A).Q.obj X)) ≅
        (weakEquivalences A).Q.obj Z,
      h.derivedIdentityAdjunction.unit.app _ ≫ e.hom = (weakEquivalences A).Q.map f := by
  let adj := h.derivedIdentityAdjunction
  have := h.rightDerivedIdentityFullyFaithful.full
  have := h.rightDerivedIdentityFullyFaithful.faithful
  have : IsIso (h.leftDerivedIdentity.map ((weakEquivalences A).Q.map f)) :=
    Localization.inverts h.leftDerivedIdentity _ _ (map_mem_map _ _ _ hf)
  have hu : IsIso (adj.unit.app ((weakEquivalences A).Q.obj Z)) :=
    adj.isIso_unit_app_of_iso (h.rightDerivedIdentityIso Z hZ)
  refine ⟨h.rightDerivedIdentity.mapIso (asIso (h.leftDerivedIdentity.map
    ((weakEquivalences A).Q.map f))) ≪≫ (@asIso _ _ _ _ _ hu).symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, asIso_inv, ← Category.assoc, IsIso.comp_inv_eq]
  exact (adj.unit.naturality ((weakEquivalences A).Q.map f)).symm

/-- Precomposition with a new weak equivalence is bijective on maps, in the original homotopy
category, into an object fibrant for the localized model structure. -/
theorem bijective_precomp_of_weakEquivalence {X Y Z : A} (f : X ⟶ Y)
    (hf : modelWeakEquivalences h.model f) (hZ : modelIsFibrant h.model Z) :
    Function.Bijective fun g : (weakEquivalences A).Q.obj Y ⟶ (weakEquivalences A).Q.obj Z ↦
      (weakEquivalences A).Q.map f ≫ g := by
  let L := h.leftDerivedIdentity
  let Q := (weakEquivalences A).Q
  have : IsIso (L.map (Q.map f)) :=
    Localization.inverts L ((modelWeakEquivalences h.model).map Q) _ (map_mem_map _ _ _ hf)
  let e (X : A) : (Q.obj X ⟶ Q.obj Z) ≃ (L.obj (Q.obj X) ⟶ h.toLocal.obj Z) :=
    ((Iso.refl _).homCongr (h.rightDerivedIdentityIso Z hZ)).trans
      (h.derivedIdentityAdjunction.homEquiv _ _).symm
  have key (g : Q.obj Y ⟶ Q.obj Z) : e X (Q.map f ≫ g) = L.map (Q.map f) ≫ e Y g := by
    simp only [e, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
      Category.assoc]
    exact h.derivedIdentityAdjunction.homEquiv_naturality_left_symm _ _
  have : (fun g : Q.obj Y ⟶ Q.obj Z ↦ Q.map f ≫ g) =
      (e X).symm ∘ (fun g ↦ L.map (Q.map f) ≫ g) ∘ e Y := by
    funext g
    exact ((e X).symm_apply_eq.2 (key g).symm).symm
  rw [this]
  refine (e X).symm.bijective.comp (Function.Bijective.comp ?_ (e Y).bijective)
  exact ⟨fun _ _ hg ↦ (cancel_epi _).1 hg, fun g ↦ ⟨inv (L.map (Q.map f)) ≫ g, by simp⟩⟩

end LeftBousfieldLocalization

end

end HigherToposTheory
