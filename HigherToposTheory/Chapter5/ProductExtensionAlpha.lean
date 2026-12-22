module

public import HigherToposTheory.Chapter5.ProductExtensionBeta
public import HigherToposTheory.Chapter5.SimplicialPresheafProjectiveModel
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter5.EnrichedProductReflection
import all HigherToposTheory.Chapter5.EnrichedProductExtensionCofibrancy

/-!
# The comparison from a diagram to its restricted finite-product extension

The second half of the proof of
[HTT Lemma 5.5.9.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=538), over an arbitrary
simplicial category with finite products. The left Kan extension of a diagram along the singleton
embedding has the value of the diagram at the product of a family, and its map to the finite-product
extension is the map to the product of the values. The map `α` is the image of this comparison
under the extension along the product functor.
-/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory EnrichedCategory Opposite Limits
open scoped MonoidalCategory Simplicial

universe u

namespace HigherToposTheory.EnrichedProductReflection.Diagram

open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open SimplicialPresheafDiagram (extend restrict component pointwiseWeakEquivalences)

variable {C : SmallSimplicialCategory.{u}} (P : Products C) (F : SimplicialPresheafDiagram C)

/-- A diagram preserves the chosen enriched products up to weak homotopy equivalence when the
map from its value at the product of each finite family, possibly empty, to the Cartesian product
of its values is a weak homotopy equivalence. -/
@[expose] def WeaklyPreservesProducts : Prop :=
  ∀ X : Family C, simplicialGeometricWeakEquivalences (productComparison P F X)

private abbrev θ (C : SmallSimplicialCategory.{u}) := Family.singletonNonempty C

/-- A representative in the extension along the singleton embedding. -/
private abbrev freeMk {X : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ} (d : C)
    (h : H X ((θ C).obj d) n) (v : (F.presheaf.value d).obj n) :
    (((extend (θ C)).obj F).presheaf.value X).obj n :=
  Quot.mk (SimplicialPresheafDiagram.Balance (θ C) F.presheaf X n) ⟨d, h, v⟩

/-- The maps from a singleton family to the members of a family, given by its universal arrow. -/
private def legArrow (X : Family.NonemptyFamily C) (n : SimplexCategoryᵒᵖ) :
    Family.SurjArrow X ((θ C).obj (P.obj X.val)) n :=
  ⟨⟨fun _ ↦ (0 : Fin 1), fun i ↦ P.leg X.val i n⟩,
    fun _ ↦ ⟨⟨0, X.property⟩, Subsingleton.elim (α := Fin 1) _ _⟩⟩

private theorem legArrow_comp {X : Family.NonemptyFamily C} {d : C} {n : SimplexCategoryᵒᵖ}
    (h : Family.SurjArrow X ((θ C).obj d) n) :
    comp (C := Family.envelopeNonempty C) (legArrow P X n)
      (((θ C).map (P.obj X.val) d).app n (P.desc fun i ↦ h.val.hom i)) = h := by
  apply Subtype.ext
  apply Family.Arrow.ext_coords
  · intro i
    exact Subsingleton.elim (α := Fin 1) _ _
  · intro i
    exact heq_of_eq (P.leg_desc (fun i ↦ h.val.hom i) i)

/-- The value of the diagram at the product maps to the free extension at the family. -/
private def freeValue (X : Family.NonemptyFamily C) :
    F.presheaf.value (P.obj X.val) ⟶ ((extend (θ C)).obj F).presheaf.value X where
  app n := ↾fun v ↦ freeMk F (P.obj X.val) (legArrow P X n) v
  naturality m n a := by
    apply ConcreteCategory.hom_ext
    intro v
    change freeMk F (P.obj X.val) (legArrow P X n) ((F.presheaf.value (P.obj X.val)).map a v) =
      freeMk F (P.obj X.val) (⟨Family.arrowMap a (legArrow P X m).val, _⟩ : Family.SurjArrow _ _ n)
        ((F.presheaf.value (P.obj X.val)).map a v)
    congr 1
    apply Subtype.ext
    exact Family.Arrow.ext_same_index rfl (funext fun i ↦ (P.map_leg X.val i a).symm)

/-- The inverse of `freeValue`, computed on representatives by the universal property. -/
private def freeRead (X : Family.NonemptyFamily C) (n : SimplexCategoryᵒᵖ) :
    (((extend (θ C)).obj F).presheaf.value X).obj n → (F.presheaf.value (P.obj X.val)).obj n :=
  Quot.lift (fun z ↦ act F (P.desc fun i ↦ z.2.1.val.hom i) z.2.2) (by
    intro a b r
    cases r with
    | step h f v =>
      change act F (P.desc fun i ↦ h.val.hom i) (act F f v) =
        act F (P.desc fun i ↦ comp (h.val.hom i) f) v
      rw [← act_comp]
      congr 1
      apply P.hom_ext
      intro i
      rw [P.leg_desc, ← comp_assoc, P.leg_desc]
      rfl)

private theorem freeValue_bijective (X : Family.NonemptyFamily C) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((freeValue P F X).app n) := by
  constructor
  · apply Function.LeftInverse.injective (g := freeRead P F X n)
    intro v
    change act F (P.desc fun i ↦ P.leg X.val i n) v = v
    have h : (P.desc fun i ↦ P.leg X.val i n) = identity (P.obj X.val) n := by
      apply P.hom_ext
      intro i
      rw [P.leg_desc, comp_identity]
    rw [h, act_id]
  · intro z
    refine Quot.inductionOn z ?_
    rintro ⟨d, h, v⟩
    refine ⟨act F (P.desc fun i ↦ h.val.hom i) v, ?_⟩
    have e := Quot.sound (SimplicialPresheafDiagram.Balance.step (i := θ C) (F := F.presheaf)
      (legArrow P X n) (P.desc fun i ↦ h.val.hom i) v)
    refine e.trans ?_
    exact congrArg (fun k ↦ freeMk F d k v) (legArrow_comp P h)

private instance (X : Family.NonemptyFamily C) : IsIso (freeValue P F X) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun n ↦ (isIso_iff_bijective _).2 (freeValue_bijective P F X n)

/-- The singleton values of the finite-product extension are the values of the diagram. -/
private def singletonValues : F ⟶ (restrict (θ C)).obj (E F) :=
  SimplicialPresheaf.Transformation.ofAction
    (fun d ↦ { app n := ↾fun v ↦ (fun _ ↦ v : ∀ _ : Fin 1, (F.presheaf.value d).obj n)
               naturality _ _ _ := rfl }) (fun x y ↦ by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨f, v⟩
    let g : Family.SurjArrow ((θ C).obj x) ((θ C).obj y) n := ((θ C).map x y).app n f
    change (fun _ : Fin 1 ↦ act F f v) = act ((restrict (θ C)).obj (E F)) f (fun _ ↦ v)
    rw [show act ((restrict (θ C)).obj (E F)) f (fun _ ↦ v) = act (E F) g (fun _ ↦ v) from
      SimplicialPresheafDiagram.restrict_act (θ C) (E F) f _,
      show act (E F) g (fun _ ↦ v) = act (EPlus F) g.val (fun _ ↦ v) from
      SimplicialPresheafDiagram.restrict_act (Family.inclusion C) (EPlus F) g _, EPlus_act_tuple]
    rfl)

/-- The map from the free extension to the finite-product extension. -/
private def freeToE : (extend (θ C)).obj F ⟶ E F :=
  SimplicialPresheafDiagram.extensionLift (θ C) (singletonValues F)

private theorem freeToE_mk {X : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ} (d : C)
    (h : Family.SurjArrow X ((θ C).obj d) n) (v : (F.presheaf.value d).obj n) :
    (component (freeToE F) X).app n (freeMk F d h v) = fun i ↦ act F (h.val.hom i) v := by
  have e : component (freeToE F) X =
      SimplicialPresheafDiagram.liftValue (θ C) (singletonValues F) X :=
    SimplicialPresheafDiagram.extensionLift_component (θ C) (singletonValues F) X
  rw [e]
  change act (E F) h ((component (singletonValues F) d).app n v) = _
  rw [show component (singletonValues F) d = _ from
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ d]
  exact (SimplicialPresheafDiagram.restrict_act (Family.inclusion C) (EPlus F) h _).trans
    (EPlus_act_tuple F h.val _)

private theorem freeValue_freeToE (X : Family.NonemptyFamily C) :
    freeValue P F X ≫ component (freeToE F) X = productComparison P F X.val := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro v
  exact freeToE_mk F _ (legArrow P X n) v

private theorem weakEquivalences_twoOutOfThree :
    simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private theorem weakEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    simplicialGeometricWeakEquivalences f := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  exact inferInstanceAs (IsIso (toKanHomotopyCategory.map f))

/-- The free extension maps to the finite-product extension by weak homotopy equivalences if the
diagram preserves nonempty finite products up to weak homotopy equivalence. -/
private theorem freeToE_weakEquivalence
    (hw : ∀ X : Family.NonemptyFamily C,
      simplicialGeometricWeakEquivalences (productComparison P F X.val)) :
    pointwiseWeakEquivalences (Family.envelopeNonempty C) (freeToE F) := by
  intro X
  have := weakEquivalences_twoOutOfThree.{u}
  refine simplicialGeometricWeakEquivalences.of_precomp (freeValue P F X) _
    (weakEquivalence_of_isIso _) ?_
  rw [freeValue_freeToE]
  exact hw X

/-- A representative in the iterated extension along the singleton embedding and products. -/
private abbrev doubleMk {d : C} {n : SimplexCategoryᵒᵖ} (X : Family.NonemptyFamily C)
    (h : H d (P.obj X.val) n) (w : (((extend (θ C)).obj F).presheaf.value X).obj n) :
    (((extend P.productNonempty).obj ((extend (θ C)).obj F)).presheaf.value d).obj n :=
  Quot.mk (SimplicialPresheafDiagram.Balance P.productNonempty
    ((extend (θ C)).obj F).presheaf d n) ⟨X, h, w⟩

/-- The unit of the iterated extension. The product functor sends the singleton family of `d` to
an object isomorphic to `d`, which gives the first arrow of the representative. -/
private def doubleUnit (d : C) : F.presheaf.value d ⟶
    ((extend P.productNonempty).obj ((extend (θ C)).obj F)).presheaf.value d where
  app n := ↾fun v ↦ doubleMk P F ((θ C).obj d) (P.leg (Family.single d) 0 n)
    (freeMk F d (identity (C := Family.envelopeNonempty C) ((θ C).obj d) n) v)
  naturality m n a := by
    apply ConcreteCategory.hom_ext
    intro v
    change doubleMk P F ((θ C).obj d) (P.leg (Family.single d) 0 n)
        (freeMk F d (identity (C := Family.envelopeNonempty C) ((θ C).obj d) n)
          ((F.presheaf.value d).map a v)) =
      doubleMk P F ((θ C).obj d)
        ((d ⟶[SSet.{u}] P.obj (Family.single d)).map a (P.leg (Family.single d) 0 m))
        (freeMk F d (((θ C).obj d ⟶[SSet.{u}] (θ C).obj d).map a
          (identity (C := Family.envelopeNonempty C) ((θ C).obj d) m))
            ((F.presheaf.value d).map a v))
    rw [P.map_leg (Family.single d) 0 a,
      map_identity (C := Family.envelopeNonempty C) ((θ C).obj d) a]

private theorem freeRead_act {X Y : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    (f : Family.SurjArrow X Y n) (w : (((extend (θ C)).obj F).presheaf.value Y).obj n) :
    freeRead P F X n (act ((extend (θ C)).obj F) f w) =
      act F (P.mapArrow f.val) (freeRead P F Y n w) := by
  rw [show act ((extend (θ C)).obj F) f w = _ from
    SimplicialPresheafDiagram.extend_act (θ C) F f w]
  refine Quot.inductionOn w ?_
  rintro ⟨e, g, v⟩
  change act F (P.desc fun i ↦ comp (f.val.hom i) (g.val.hom (f.val.index i))) v =
    act F (P.mapArrow f.val) (act F (P.desc fun i ↦ g.val.hom i) v)
  rw [← act_comp]
  congr 1
  apply P.hom_ext
  intro i
  rw [P.leg_desc, ← comp_assoc, P.leg_mapArrow, comp_assoc, P.leg_desc]

/-- The inverse of `doubleUnit` on representatives. -/
private def doubleRead (d : C) (n : SimplexCategoryᵒᵖ) :
    (((extend P.productNonempty).obj ((extend (θ C)).obj F)).presheaf.value d).obj n →
      (F.presheaf.value d).obj n :=
  Quot.lift (fun z ↦ act F z.2.1 (freeRead P F z.1 n z.2.2)) (by
    intro a b r
    cases r with
    | step h f v =>
      change act F h (freeRead P F _ n (act ((extend (θ C)).obj F) f v)) =
        act F (comp h (P.mapArrow f.val)) (freeRead P F _ n v)
      rw [freeRead_act, act_comp]
      rfl)

private theorem doubleMk_balance {d : C} {n : SimplexCategoryᵒᵖ} {X Y : Family.NonemptyFamily C}
    (h : H d (P.obj X.val) n) (f : Family.SurjArrow X Y n) (e : C)
    (g : Family.SurjArrow Y ((θ C).obj e) n) (v : (F.presheaf.value e).obj n) :
    doubleMk P F X h (freeMk F e (comp (C := Family.envelopeNonempty C) f g) v) =
      doubleMk P F Y (comp h (P.mapArrow f.val)) (freeMk F e g v) := by
  have s := Quot.sound (SimplicialPresheafDiagram.Balance.step (i := P.productNonempty)
    (F := ((extend (θ C)).obj F).presheaf) h f (freeMk F e g v))
  rwa [show SimplicialPresheafDiagram.act ((extend (θ C)).obj F).presheaf f (freeMk F e g v) = _
    from SimplicialPresheafDiagram.extend_act (θ C) F f _] at s

private theorem doubleUnit_bijective (d : C) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((doubleUnit P F d).app n) := by
  constructor
  · apply Function.LeftInverse.injective (g := doubleRead P F d n)
    intro v
    change act F (P.leg (Family.single d) 0 n)
      (act F (P.desc (X := Family.single d) fun _ ↦ identity d n) v) = v
    rw [← act_comp, P.leg_desc, act_id]
  · intro z
    refine Quot.inductionOn z ?_
    rintro ⟨X, h, w⟩
    obtain ⟨v, rfl⟩ := (freeValue_bijective P F X n).2 w
    let e := P.obj X.val
    let one := identity (C := Family.envelopeNonempty C) ((θ C).obj e) n
    refine ⟨act F h v, ?_⟩
    change doubleMk P F ((θ C).obj d) (P.leg (Family.single d) 0 n)
      (freeMk F d (identity (C := Family.envelopeNonempty C) ((θ C).obj d) n) (act F h v)) =
        doubleMk P F X h (freeMk F e (legArrow P X n) v)
    have h₁ : freeMk F d (identity (C := Family.envelopeNonempty C) ((θ C).obj d) n)
        (act F h v) = freeMk F e (comp (C := Family.envelopeNonempty C)
          (((θ C).map d e).app n h) one) v := by
      refine (Quot.sound (SimplicialPresheafDiagram.Balance.step (i := θ C) (F := F.presheaf)
        (identity (C := Family.envelopeNonempty C) ((θ C).obj d) n) h v)).trans ?_
      exact congrArg (fun k ↦ freeMk F e k v)
        ((identity_comp (C := Family.envelopeNonempty C) _).trans
          (comp_identity (C := Family.envelopeNonempty C) _).symm)
    have h₂ : legArrow P X n = comp (C := Family.envelopeNonempty C) (legArrow P X n) one :=
      (comp_identity (C := Family.envelopeNonempty C) _).symm
    rw [h₁, h₂, doubleMk_balance, doubleMk_balance]
    refine congrArg (fun k ↦ doubleMk P F ((θ C).obj e) k (freeMk F e one v)) ?_
    refine (P.leg_mapArrow (((θ C).map d e).app n h).val (0 : Fin 1)).trans ?_
    change comp h (P.leg (Family.single e) 0 n) = _
    refine congrArg (comp h) ?_
    apply P.hom_ext
    intro i
    exact (P.leg_mapArrow (legArrow P X n).val i).symm

private instance (d : C) : IsIso (doubleUnit P F d) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun n ↦ (isIso_iff_bijective _).2 (doubleUnit_bijective P F d n)

/-- The map `α` is the image of the comparison from the free extension under the extension along
the product functor. -/
private theorem doubleUnit_extend (d : C) :
    doubleUnit P F d ≫ component ((extend P.productNonempty).map (freeToE F)) d =
      component (alpha P F) d := by
  rw [SimplicialPresheafDiagram.extend_component, alpha]
  rw [show component (SimplicialPresheaf.Transformation.ofAction (alphaComponent P F) _) d = _ from
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ d]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro v
  change restrictedMk P F ((θ C).obj d) (P.leg (Family.single d) 0 n)
    ((component (freeToE F) ((θ C).obj d)).app n (freeMk F d _ v)) =
      restrictedMk P F ((θ C).obj d) (P.leg (Family.single d) 0 n) (fun _ ↦ v)
  rw [freeToE_mk]
  exact congrArg (restrictedMk P F ((θ C).obj d) (P.leg (Family.single d) 0 n))
    (funext fun _ ↦ act_id F d v)

variable {F}

/-- The map `α` in the proof of HTT Lemma 5.5.9.9, for an arbitrary simplicial category with
finite products. It is a pointwise weak homotopy equivalence at each projectively cofibrant
diagram that preserves nonempty finite products up to weak homotopy equivalence. -/
theorem alpha_weakEquivalence {I : SimplicialPresheafDiagram C} (hI : IsInitial I)
    (hF : projectiveCofibrations C (hI.to F))
    (hw : ∀ X : Family C, 0 < X.size →
      simplicialGeometricWeakEquivalences (productComparison P F X)) (d : C) :
    simplicialGeometricWeakEquivalences (component (alpha P F) d) := by
  have hbar := freeToE_weakEquivalence P F (fun X ↦ hw X.val X.property)
  have hE := extension_projectivelyCofibrant hI hF
  have hfree : projectiveCofibrations (Family.envelopeNonempty C)
      ((extensionIsInitial hI).to ((extend (θ C)).obj F)) :=
    SimplicialPresheafDiagram.extend_projectivelyCofibrant (θ C) hI (extensionIsInitial hI) hF
  have := weakEquivalences_twoOutOfThree.{u}
  rw [← doubleUnit_extend]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (weakEquivalence_of_isIso _)
    (SimplicialPresheafDiagram.extend_map_weakEquivalence P.productNonempty
      (extensionIsInitial hI) hfree hE (freeToE F) hbar d)

/-- The second assertion of HTT Lemma 5.5.9.9 for an arbitrary simplicial category with finite
products, when the value at the terminal object is already a Kan complex. Over a discrete
simplicial category `ProductPreservingDiagramModel.unit_weakEquivalence` removes that condition. -/
theorem unit_weakEquivalence_of_kanComplex {I : SimplicialPresheafDiagram C} (hI : IsInitial I)
    (hF : projectiveCofibrations C (hI.to F)) (hw : WeaklyPreservesProducts P F)
    [(terminalValue P F).KanComplex] (d : C) :
    simplicialGeometricWeakEquivalences (component (unit P F) d) := by
  have hK : IsWeaklyContractible (terminalValue P F) := by
    refine (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (hw Products.terminalFamily)).2 ?_
    have : IsIso (SSet.stdSimplex.isTerminalObj₀.from (tuple fun i ↦
        F.presheaf.value ((Products.terminalFamily (C := C)).obj i))) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro n
      refine (isIso_iff_bijective _).2 ⟨fun x y _ ↦ funext fun i ↦ i.elim0, fun y ↦
        ⟨fun i ↦ i.elim0, (SSet.yonedaEquiv (n := n.unop)).symm.injective
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩
    exact weakEquivalence_of_isIso _
  have := weakEquivalences_twoOutOfThree.{u}
  rw [unit, SimplicialPresheafDiagram.component_comp]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (alpha_weakEquivalence P hI hF (fun X _ ↦ hw X) d) (beta_weakEquivalence P F d hK)

end HigherToposTheory.EnrichedProductReflection.Diagram
