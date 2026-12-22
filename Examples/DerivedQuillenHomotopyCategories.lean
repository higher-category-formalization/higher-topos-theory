module

import all Examples.DerivedQuillenAdjunction
import HigherToposTheory.Chapter1.TrivialModelStructure
import HigherToposTheory.Chapter5.DerivedQuillenHomotopyCategories
import Mathlib.CategoryTheory.SingleObj

/-!
A complete lattice with the discrete simplicial enrichment is a simplicial model category in which
only the isomorphisms are weak equivalences. The constant-bottom and constant-top adjoints between
two walking arrows form a simplicial Quillen adjunction for these structures. HTT Remark 5.2.4.7
then determines the associated functors between the nerves on all vertices: the left one is constant
at `false` and the right one is constant at `1`.
-/

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits
open MonoidalCategory Opposite SSet
open HigherToposTheory.SplitUniverseQuillen (BifibrantCategory)
open HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Tensors

variable {P : Type} [CompleteLattice P]

private local instance : ModelCategory (Underlying P) := trivialModelStructure _

private abbrev under (x : Underlying P) : P := (original P).obj x
private abbrev over (p : P) : Underlying P := (originalInverse P).obj p
private abbrev overMap {x y : Underlying P} (h : under x ≤ under y) : x ⟶ y :=
  (originalInverse P).map (homOfLE h)

private instance (K : SSet.{0}) (x y : Underlying P) : Subsingleton (K ⟶ (x ⟶[SSet.{0}] y)) := by
  constructor
  intro f g
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro a
  exact Subsingleton.elim (α := under x ⟶ under y) _ _

private theorem nonempty_zero {K : SSet.{0}} {n : SimplexCategoryᵒᵖ} (a : K.obj n) :
    Nonempty (K _⦋0⦌) := ⟨K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op a⟩

/-- A map to a mapping space exists as soon as one vertex implies the relation. -/
private def toHom (K : SSet.{0}) (x y : Underlying P)
    (h : Nonempty (K _⦋0⦌) → under x ≤ under y) : K ⟶ (x ⟶[SSet.{0}] y) where
  app _ := ↾fun a ↦ (homOfLE (h (nonempty_zero a)) : under x ⟶ under y)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Subsingleton.elim (α := under x ⟶ under y) _ _

private theorem le_of_hom {K : SSet.{0}} {x y : Underlying P} (f : K ⟶ (x ⟶[SSet.{0}] y))
    (h : Nonempty (K _⦋0⦌)) : under x ≤ under y :=
  leOfHom (show under x ⟶ under y from f.app (op ⦋0⦌) h.some)

open scoped Classical in
private def tensorValue (x : P) (K : SSet.{0}) : P := if Nonempty (K _⦋0⦌) then x else ⊥

open scoped Classical in
private def cotensorValue (K : SSet.{0}) (x : P) : P := if Nonempty (K _⦋0⦌) then x else ⊤

private theorem tensorValue_le_iff (x y : P) (K : SSet.{0}) :
    tensorValue x K ≤ y ↔ (Nonempty (K _⦋0⦌) → x ≤ y) := by
  unfold tensorValue
  split_ifs with h <;> simp [h]

private theorem le_cotensorValue_iff (x y : P) (K : SSet.{0}) :
    x ≤ cotensorValue K y ↔ (Nonempty (K _⦋0⦌) → x ≤ y) := by
  unfold cotensorValue
  split_ifs with h <;> simp [h]

private theorem isIso_of_le (K : SSet.{0}) (x y z w : Underlying P)
    (h : (Nonempty (K _⦋0⦌) → under x ≤ under y) → under z ≤ under w)
    (φ : (z ⟶[SSet.{0}] w) ⟶ (ihom K).obj (x ⟶[SSet.{0}] y)) : IsIso φ := by
  let j : (ihom K).obj (x ⟶[SSet.{0}] y) ⟶ (z ⟶[SSet.{0}] w) := toHom _ z w fun ⟨a⟩ ↦
    h fun ⟨k⟩ ↦ leOfHom (show under x ⟶ under y from
      ((ihom.ev K).app (x ⟶[SSet.{0}] y)).app (op ⦋0⦌) (k, a))
  refine ⟨j, Subsingleton.elim (α := (z ⟶[SSet.{0}] w) ⟶ (z ⟶[SSet.{0}] w)) _ _, ?_⟩
  apply (ihom.adjunction K).homEquiv _ _ |>.symm.injective
  exact Subsingleton.elim (α := _ ⟶ (x ⟶[SSet.{0}] y)) _ _

private def tensorCotensor : SimplicialTensorCotensor (C := Underlying P) where
  tensor :=
    { obj := fun x ↦
        { obj := fun K ↦ over (tensorValue (under x) K)
          map := fun {K L} f ↦ overMap ((tensorValue_le_iff _ _ _).2 fun h ↦
            (tensorValue_le_iff _ _ _).1 le_rfl (h.map (f.app _)))
          map_id := fun _ ↦ Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      map := fun {x y} f ↦
        { app := fun K ↦ overMap ((tensorValue_le_iff _ _ _).2 fun h ↦
            (leOfHom ((original P).map f)).trans ((tensorValue_le_iff _ _ _).1 le_rfl h))
          naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
      map_id := fun _ ↦ NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)
      map_comp := fun _ _ ↦ NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _) }
  cotensor :=
    { obj := fun K ↦
        { obj := fun x ↦ over (cotensorValue K.unop (under x))
          map := fun {x y} f ↦ overMap ((le_cotensorValue_iff _ _ _).2 fun h ↦
            ((le_cotensorValue_iff _ _ _).1 le_rfl h).trans (leOfHom ((original P).map f)))
          map_id := fun _ ↦ Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      map := fun {K L} f ↦
        { app := fun x ↦ overMap ((le_cotensorValue_iff _ _ _).2 fun h ↦
            (le_cotensorValue_iff _ _ _).1 le_rfl (h.map (f.unop.app _)))
          naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
      map_id := fun _ ↦ NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)
      map_comp := fun _ _ ↦ NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _) }
  tensorHom := ParametrizedAdjunction.mk' (fun x ↦ CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun K y ↦
        { toFun := fun f ↦ toHom K x y
            ((tensorValue_le_iff _ _ _).1 (leOfHom ((original P).map f)))
          invFun := fun f ↦ overMap ((tensorValue_le_iff _ _ _).2 (le_of_hom f))
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim (α := K ⟶ (x ⟶[SSet.{0}] y)) _ _ }
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun {K _ y} _ _ ↦
        Subsingleton.elim (α := K ⟶ (x ⟶[SSet.{0}] y)) _ _ })
    (fun {x _} _ {K y} _ ↦ Subsingleton.elim (α := K ⟶ (x ⟶[SSet.{0}] y)) _ _)
  tensorCotensor := ParametrizedAdjunction.mk' (fun K ↦ CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun x y ↦
        { toFun := fun f ↦ overMap ((le_cotensorValue_iff _ _ _).2
            ((tensorValue_le_iff _ _ _).1 (leOfHom ((original P).map f))))
          invFun := fun f ↦ overMap ((tensorValue_le_iff _ _ _).2
            ((le_cotensorValue_iff _ _ _).1 (leOfHom ((original P).map f))))
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ })
    (by intros; exact Subsingleton.elim _ _)
  isIso_tensor x y K := isIso_of_le K x y _ _ (tensorValue_le_iff _ _ _).2 _
  isIso_cotensor x y K := isIso_of_le K x y _ _ (le_cotensorValue_iff _ _ _).2 _

private theorem isIso_of_ge {x y : Underlying P} (f : x ⟶ y) (h : under y ≤ under x) : IsIso f :=
  ⟨overMap h, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

private theorem le_tensorValue_of_nonempty {K : SSet.{0}} (h : Nonempty (K _⦋0⦌)) (x : P) :
    x ≤ tensorValue x K := (tensorValue_le_iff _ _ _).1 le_rfl h

private theorem nonempty_of_weakEquivalence {K L : SSet.{0}} {j : K ⟶ L}
    (hj : simplicialGeometricWeakEquivalences j) (h : Nonempty (L _⦋0⦌)) : Nonempty (K _⦋0⦌) := by
  have : IsIso (SSet.π₀Functor.map j) :=
    simplicialGeometricWeakEquivalences_invertedBy_components j hj
  obtain ⟨a, -⟩ := (inv (SSet.π₀Functor.map j) (π₀.mk h.some)).mk_surjective
  exact ⟨a⟩

private theorem latticeModel : IsSimplicialModelCategory.{0} (Underlying P) := by
  refine ⟨tensorCotensor, fun _ _ _ _ _ _ _ _ ↦ trivialModelStructure_cofibration _ _, ?_⟩
  intro A B K L i j hi hj h
  refine ⟨(cofibration_iff _).1 (trivialModelStructure_cofibration _ _),
    (weakEquivalence_iff _).1 ((trivialModelStructure_weakEquivalence_iff _ _).2 ?_)⟩
  let T := tensorCotensor (P := P)
  let Q := Functor.PushoutObjObj.ofHasPushout T.tensor i j
  change IsIso Q.ι
  apply isIso_of_ge
  change tensorValue (under B) L ≤ under Q.pt
  refine (tensorValue_le_iff _ _ _).2 fun hL ↦ ?_
  rcases h with h | h
  · have : IsIso i := (trivialModelStructure_weakEquivalence_iff _ i).1 h
    exact (leOfHom ((original P).map (inv i))).trans
      (((le_tensorValue_of_nonempty hL _)).trans (leOfHom ((original P).map Q.inr)))
  · exact (le_tensorValue_of_nonempty (nonempty_of_weakEquivalence
      ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1 h).2 hL) _).trans
      (leOfHom ((original P).map Q.inl))

end Tensors

private local instance {P : Type} [CompleteLattice P] : ModelCategory (Underlying P) :=
  trivialModelStructure _

private theorem latticeQuillen : IsQuillenAdjunction ordinaryAdj where
  map_cofibration _ _ _ _ := (cofibration_iff _).1 (trivialModelStructure_cofibration _ _)
  map_trivialCofibration _ _ f hf := by
    have : IsIso f :=
      (trivialModelStructure_weakEquivalence_iff _ f).1 ((weakEquivalence_iff f).2 hf.2)
    exact ⟨(cofibration_iff _).1 (trivialModelStructure_cofibration _ _),
      (weakEquivalence_iff _).1 ((trivialModelStructure_weakEquivalence_iff _ _).2 inferInstance)⟩

private def enrichedAdjunction :
    HigherToposTheory.SplitUniverseQuillen.ObjectPresentation.Adjunction left right where
  counit := enrichedAdj.counit
  isIso_mate c d := by
    rw [show mate left right c d (enrichedAdj.counit.app d) =
      simplicialCounitMate left right c (enrichedAdj.counit.app d) from
        (simplicialCounitMate_eq_counitMate left right c d _).symm]
    exact enrichedAdj.isIso_mate c d

/-- Objects of a lattice which become isomorphic in the localization are equal. -/
private theorem eq_of_localized_iso {P : Type} [CompleteLattice P] {x y : Underlying P}
    (e : (weakEquivalences (Underlying P)).Q.obj x ≅ (weakEquivalences (Underlying P)).Q.obj y) :
    (original P).obj x = (original P).obj y := by
  have h : (weakEquivalences (Underlying P)).IsInvertedBy (𝟭 _) := fun _ _ f hf ↦
    (trivialModelStructure_weakEquivalence_iff _ f).1 ((weakEquivalence_iff f).2 hf)
  let Q := (weakEquivalences (Underlying P)).Q
  let i : x ≅ y := ((Localization.fac (𝟭 _) h Q).app x).symm ≪≫
    (Localization.lift (𝟭 _) h Q).mapIso e ≪≫ (Localization.fac (𝟭 _) h Q).app y
  exact le_antisymm (leOfHom ((original P).map i.hom)) (leOfHom ((original P).map i.inv))

private def bifibrantObject {P : Type} [CompleteLattice P] (x : Underlying P) :
    BifibrantCategory (Disc P) :=
  ⟨x, trivialModelStructure_cofibration _ _, trivialModelStructure_fibration _ _⟩

set_option maxHeartbeats 900000 in
example : ∃ f g, (correspondence left).IsAssociatedLeft f ∧
    (correspondence left).IsAssociatedRight g ∧
    (∀ x : Fin 2, (simplicialNerveVertexEquiv _ (f.app (op ⦋0⦌)
      (vertex.{0, 0, 0} _ (bifibrantObject ((originalInverse (Fin 2)).obj x)))).down).val =
        (originalInverse Bool).obj false) ∧
    ∀ y : Bool, (simplicialNerveVertexEquiv _ (g.app (op ⦋0⦌)
      (vertex.{0, 0, 0} _ (bifibrantObject ((originalInverse Bool).obj y)))).down).val =
        (originalInverse (Fin 2)).obj 1 := by
  obtain ⟨f, g, hf, hg⟩ := exists_originalDerivedTransitions latticeQuillen enrichedAdjunction
    latticeModel latticeModel
  refine ⟨f, g, hf, hg, ?_⟩
  obtain ⟨⟨K, hK⟩, ⟨J, hJ⟩⟩ := And.intro hf hg
  obtain ⟨α, β, -⟩ := exists_derivedFunctor_comparison latticeQuillen enrichedAdjunction
    latticeModel latticeModel K hK J hJ
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · let a : Underlying (Fin 2) := (originalInverse (Fin 2)).obj x
    have : IsCofibrant a := trivialModelStructure_cofibration _ _
    exact (eq_of_localized_iso (P := Bool) ((asIso (latticeQuillen.leftComparison.app a)).symm ≪≫
      α.app (HomotopyCategory.mk (vertex.{0, 0, 0} _ (bifibrantObject a))))).symm
  · let b : Underlying Bool := (originalInverse Bool).obj y
    have : IsFibrant b := trivialModelStructure_fibration _ _
    exact eq_of_localized_iso (P := Fin 2) (β.app (HomotopyCategory.mk
      (vertex.{0, 0, 0} _ (bifibrantObject b))) ≪≫
        (asIso (latticeQuillen.rightComparison.app b)).symm)

/-! The compatibility of the two comparisons with the adjunctions excludes a wrong adjunction. On
the one-object category of a commutative group, every element `z` gives an adjunction of the identity
functor with itself, whose unit is `z`. If the comparisons of the functors are identities, then only
the adjunction with `z = 1` corresponds to the identity adjunction. -/

section WrongAdjunction

variable {Z : Type} [CommGroup Z]

private def centralIso (z : Z) : 𝟭 (SingleObj Z) ≅ 𝟭 (SingleObj Z) :=
  NatIso.ofComponents (fun _ ↦ ⟨z, z⁻¹, inv_mul_cancel z, mul_inv_cancel z⟩)
    fun _ ↦ mul_comm _ _

private def centralAdjunction (z : Z) : 𝟭 (SingleObj Z) ⊣ 𝟭 (SingleObj Z) :=
  (CategoryTheory.Adjunction.id (C := SingleObj Z)).ofNatIsoLeft (centralIso z)

private theorem centralAdjunction_homEquiv (z : Z) {a b : SingleObj Z} (φ : a ⟶ b) :
    (centralAdjunction z).homEquiv a b φ = (centralIso z).hom.app a ≫ φ := by
  rw [centralAdjunction, CategoryTheory.Adjunction.homEquiv_ofNatIsoLeft_apply]
  exact (CategoryTheory.Adjunction.homEquiv_unit _ _ _ _).trans (Category.id_comp _)

example (z : Z) : (∀ (a b : SingleObj Z) (φ : a ⟶ b),
    (CategoryTheory.Adjunction.id (C := SingleObj Z)).homEquiv a b (𝟙 a ≫ φ) =
      (centralAdjunction z).homEquiv a b φ ≫ 𝟙 b) ↔ z = 1 := by
  have key (a b : SingleObj Z) (φ : a ⟶ b) :
      (CategoryTheory.Adjunction.id (C := SingleObj Z)).homEquiv a b φ = φ :=
    (CategoryTheory.Adjunction.homEquiv_unit _ _ _ _).trans (Category.id_comp _)
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h' := h (SingleObj.star Z) (SingleObj.star Z) (𝟙 _)
    rw [key, centralAdjunction_homEquiv] at h'
    have h' : (1 : Z) * 1 = 1 * (1 * z) := h'
    simpa using h'.symm
  · rintro rfl a b φ
    rw [key, centralAdjunction_homEquiv]
    exact (one_mul (φ * (1 : Z))).symm

end WrongAdjunction
