module

public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter1.TrivialModelStructure
public import HigherToposTheory.Chapter1.WeakExponentialMappingPullback
public import Mathlib.CategoryTheory.Limits.Lattice
import HigherToposTheory.Chapter1.HomotopyLeftKanReplacement
import Mathlib.Order.CompleteLattice.Finset

/-!
# Multiplication does not transfer along Quillen equivalences

A counterexample to
[HTT Remark A.3.6.7, p. 899](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=917)
(April 9, 2017), with condition (∗) of Definition A.3.6.5 as printed.

Let `l : A → B` and `u : B → A` be a Galois insertion of finite lattices. Then `A` has a model
structure in which every map is a cofibration and `x ≤ y` is a weak equivalence when `l x = l y`.
The adjunction `l ⊣ u` is a Quillen equivalence to `B` with the trivial model structure.
If multiplication by `u y` preserves homotopy colimits in `A`, then `l (x ⊓ u y) = l x ⊓ y` for
every `x`: the strict product `x ⊓ u y` has to be a homotopy product also when `x` is not fibrant.
For a distributive lattice `B`, multiplication in `B` always preserves homotopy colimits.
So a Galois insertion onto a distributive lattice is a counterexample if `l (x ⊓ u y) ≠ l x ⊓ y` for
some `x` and `y`.
The smallest one is a reflection of the four-element Boolean algebra onto a chain of length three.
-/

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomotopicalAlgebra
open MorphismProperty CompleteLattice

namespace HigherToposTheory

namespace GaloisModel

universe u

variable {A B : Type u} [CompleteLattice A] [CompleteLattice B] {l : A → B} {r : B → A}

private theorem retract_eq {x y x' y' : A} {i : x ⟶ y} {j : x' ⟶ y'}
    (h : RetractArrow i j) : x = x' ∧ y = y' :=
  ⟨le_antisymm (leOfHom h.i.left) (leOfHom h.r.left),
    le_antisymm (leOfHom h.i.right) (leOfHom h.r.right)⟩

private theorem hasLift {a b x y : A} (i : a ⟶ b) (p : x ⟶ y)
    (h : a ≤ x → b ≤ y → b ≤ x) : HasLiftingProperty i p :=
  ⟨fun {f g} _ ↦ CommSq.HasLift.mk' ⟨homOfLE (h (leOfHom f) (leOfHom g)),
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- The model structure of a Galois connection `l ⊣ r` on the source of `l`. Every map is a
cofibration, `x ≤ y` is a weak equivalence when `l x = l y`, and it is a fibration when
`r (l x) ⊓ y ≤ x`. -/
@[expose, instance_reducible] def modelStructure (gc : GaloisConnection l r) :
    ModelCategory A := by
  letI : CategoryWithCofibrations A := ⟨⊤⟩
  letI : CategoryWithFibrations A := ⟨fun x y _ ↦ r (l x) ⊓ y ≤ x⟩
  letI : CategoryWithWeakEquivalences A := ⟨fun x y _ ↦ l x = l y⟩
  have hW {x y : A} (f : x ⟶ y) : weakEquivalences A f ↔ l x = l y := Iff.rfl
  have hF {x y : A} (f : x ⟶ y) : fibrations A f ↔ r (l x) ⊓ y ≤ x := Iff.rfl
  have hC {x y : A} (f : x ⟶ y) : cofibrations A f := trivial
  exact {
    cm2 := {
      comp_mem _ _ hf hg := (hW _).2 (((hW _).1 hf).trans ((hW _).1 hg))
      of_postcomp _ _ hg hfg := (hW _).2 (((hW _).1 hfg).trans ((hW _).1 hg).symm)
      of_precomp _ _ hf hfg := (hW _).2 (((hW _).1 hf).symm.trans ((hW _).1 hfg)) }
    cm3a := ⟨by
      intro _ _ _ _ _ _ h hg
      obtain ⟨rfl, rfl⟩ := retract_eq h
      exact hg⟩
    cm3b := ⟨by
      intro _ _ _ _ _ _ h hg
      obtain ⟨rfl, rfl⟩ := retract_eq h
      exact hg⟩
    cm3c := ⟨by intros; exact hC _⟩
    cm4a := by
      intro a b x y i p _ hi hp
      refine hasLift i p fun hax hby ↦ ?_
      refine (le_inf ?_ hby).trans ((hF p).1 hp.mem)
      exact (gc.le_u_l b).trans (gc.monotone_u ((hW i).1 hi.mem ▸ gc.monotone_l hax))
    cm4b := by
      intro a b x y i p _ hp hw
      refine hasLift i p fun _ hby ↦ hby.trans (le_trans (le_inf ?_ le_rfl) ((hF p).1 hp.mem))
      exact ((hW p).1 hw.mem).symm ▸ gc.le_u_l y
    cm5a := ⟨fun {x y} f ↦ ⟨{
      Z := r (l x) ⊓ y
      i := homOfLE (le_inf (gc.le_u_l x) (leOfHom f))
      p := homOfLE inf_le_right
      hi := ⟨hC _, (hW _).2 (le_antisymm
        (gc.monotone_l (le_inf (gc.le_u_l x) (leOfHom f)))
        ((gc.monotone_l inf_le_left).trans (gc.l_u_l_eq_l x).le))⟩
      hp := (hF _).2 (inf_le_inf_right y (gc.monotone_u
        ((gc.monotone_l inf_le_left).trans (gc.l_u_l_eq_l x).le))) }⟩⟩
    cm5b := ⟨fun {x y} f ↦ ⟨{
      Z := y
      i := f
      p := 𝟙 y
      hi := hC f
      hp := ⟨(hF _).2 inf_le_right, (hW _).2 rfl⟩ }⟩⟩ }

/-- Every map is a cofibration. -/
theorem cofibration (gc : GaloisConnection l r) {x y : A} (f : x ⟶ y) :
    letI := modelStructure gc
    Cofibration f :=
  letI := modelStructure gc
  ⟨trivial⟩

/-- The weak equivalences are the maps which `l` makes invertible. -/
theorem weakEquivalence_iff (gc : GaloisConnection l r) {x y : A} (f : x ⟶ y) :
    letI := modelStructure gc
    WeakEquivalence f ↔ l x = l y :=
  letI := modelStructure gc
  ⟨fun h ↦ h.mem, fun h ↦ ⟨h⟩⟩

/-- The fibrations are the maps `x ≤ y` with `r (l x) ⊓ y ≤ x`. -/
theorem fibration_iff (gc : GaloisConnection l r) {x y : A} (f : x ⟶ y) :
    letI := modelStructure gc
    Fibration f ↔ r (l x) ⊓ y ≤ x :=
  letI := modelStructure gc
  ⟨fun h ↦ h.mem, fun h ↦ ⟨h⟩⟩

/-- The fibrant objects are the closed elements. -/
theorem isFibrant_iff (gc : GaloisConnection l r) (x : A) :
    letI := modelStructure gc
    IsFibrant x ↔ r (l x) = x := by
  let := modelStructure gc
  rw [isFibrant_iff_of_isTerminal (homOfLE le_top : x ⟶ ⊤) isTerminalTop, fibration_iff gc,
    inf_top_eq]
  exact ⟨fun h ↦ le_antisymm h (gc.le_u_l x), le_of_eq⟩


/-- The Galois connection, as an adjunction of poset categories, is a Quillen adjunction to the
trivial model structure. -/
theorem isQuillenAdjunction (gc : GaloisConnection l r) :
    letI := modelStructure gc
    letI := trivialModelStructure B
    IsQuillenAdjunction gc.adjunction := by
  let := modelStructure gc
  let := trivialModelStructure B
  refine ⟨fun _ _ _ _ ↦ (cofibration_iff _).1 (trivialModelStructure_cofibration _ _),
    fun x y f hf ↦ ⟨(cofibration_iff _).1 (trivialModelStructure_cofibration _ _), ?_⟩⟩
  have h : l x = l y := (weakEquivalence_iff gc f).1
    ((HomotopicalAlgebra.weakEquivalence_iff _).2 hf.2)
  refine (HomotopicalAlgebra.weakEquivalence_iff _).1
    ((trivialModelStructure_weakEquivalence_iff _ _).2 ?_)
  exact ⟨homOfLE h.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- For a Galois insertion this is a Quillen equivalence. -/
theorem isEquivalence_leftDerived (gi : GaloisInsertion l r) :
    letI := modelStructure gi.gc
    letI := trivialModelStructure B
    (isQuillenAdjunction gi.gc).leftDerived.IsEquivalence := by
  let := modelStructure gi.gc
  let := trivialModelStructure B
  rw [IsQuillenAdjunction.left_isEquivalence_iff_criterion]
  intro x y _ _ f
  rw [weakEquivalence_iff gi.gc, trivialModelStructure_weakEquivalence_iff]
  change l x = l (r y) ↔ _
  rw [gi.l_u_eq]
  refine ⟨fun h ↦ ⟨homOfLE h.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun h ↦ ?_⟩
  exact le_antisymm (leOfHom ((gi.gc.adjunction.homEquiv x y).symm f)) (leOfHom (inv
    ((gi.gc.adjunction.homEquiv x y).symm f)))

/-- If the trivial fibrations of a poset are the isomorphisms, every diagram is projectively
cofibrant. -/
private theorem projectivelyCofibrant {J : Type u} [PartialOrder J] [ModelCategory A]
    (hA : ∀ {x y : A} (f : x ⟶ y), trivialFibrations A f → y ≤ x) (F : J ⥤ A) :
    ProjectivelyCofibrant F := by
  intro X Y p hp
  have h (j : J) : Y.obj j ≤ X.obj j := hA (p.app j) ⟨hp.1 j, hp.2 j⟩
  refine ⟨fun {_ g} _ ↦ CommSq.HasLift.mk' ⟨g ≫ { app := fun j ↦ homOfLE (h j) }, ?_, ?_⟩⟩
  · exact initial.hom_ext _ _
  · ext j
    exact Subsingleton.elim _ _

/-- Every diagram on a poset is projectively cofibrant, because every map is a cofibration and
the trivial fibrations are the isomorphisms. -/
theorem projectivelyCofibrant_modelStructure (gc : GaloisConnection l r) {J : Type u}
    [PartialOrder J] (F : J ⥤ A) :
    letI := modelStructure gc
    ProjectivelyCofibrant F := by
  let := modelStructure gc
  refine projectivelyCofibrant (fun {x y} f hf ↦ ?_) F
  have hF := (fibration_iff gc f).1 ((HomotopicalAlgebra.fibration_iff _).2 hf.1)
  have hW := (weakEquivalence_iff gc f).1 ((HomotopicalAlgebra.weakEquivalence_iff _).2 hf.2)
  exact (le_inf (hW ▸ gc.le_u_l y) le_rfl).trans hF

/-- If multiplication by the fibrant object `r y` preserves homotopy colimits, already
diagrams on a point show that `l` commutes with the meet with `r y`: the strict product
`x ⊓ r y` presents the homotopy product also when `x` is not fibrant. -/
theorem map_inf_of_multiplicationPreservesHomotopyColimits (gi : GaloisInsertion l r)
    [IsLocallyPresentable.{u} A] (y : B)
    (h : letI := modelStructure gi.gc; MultiplicationPreservesHomotopyColimits.{u} (r y))
    (x : A) : l (x ⊓ r y) = l x ⊓ y := by
  let := modelStructure gi.gc
  let Q := MorphismProperty.Q (weakEquivalences A)
  let F : PUnit.{u + 1} ⥤ A := (Functor.const _).obj x
  let F' : PUnit.{u + 1} ⥤ A := (Functor.const _).obj (x ⊓ r y)
  obtain ⟨hp⟩ := h PUnit.{u + 1} F F' (projectivelyCofibrant_modelStructure gi.gc F)
    (projectivelyCofibrant_modelStructure gi.gc F')
    { app := fun _ ↦ homOfLE inf_le_left } { app := fun _ ↦ homOfLE inf_le_right }
    (fun j ↦ (weakEquivalence_iff gi.gc _).2 (congrArg l (prod_eq_inf (x := x) (y := r y)).symm))
  have hF : colimit F = x := by rw [colimit_eq_iSup]; exact ciSup_const
  have hF' : colimit F' = x ⊓ r y := by rw [colimit_eq_iSup]; exact ciSup_const
  -- The closure of `x` is weakly equivalent to `x`, so its meet with `r y` maps to both factors.
  let z := r (l x) ⊓ r y
  let i : colimit F ⟶ r (l x) := homOfLE (hF.le.trans (gi.gc.le_u_l x))
  have : WeakEquivalence i := (weakEquivalence_iff gi.gc _).2 (by
    rw [hF, gi.gc.l_u_l_eq_l])
  have : IsIso (Q.map i) := (weakEquivalence_iff_localization_isIso i).1 inferInstance
  let s : Q.obj z ⟶ Q.obj (colimit F') := BinaryFan.IsLimit.lift hp
    (Q.map (homOfLE inf_le_left : z ⟶ r (l x)) ≫ inv (Q.map i)) (Q.map (homOfLE inf_le_right))
  -- `l` factors through the homotopy category.
  have hl : (weakEquivalences A).IsInvertedBy gi.gc.monotone_l.functor := fun _ _ f hf ↦
    ⟨homOfLE ((weakEquivalence_iff gi.gc f).1
      ((HomotopicalAlgebra.weakEquivalence_iff _).2 hf)).ge,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  let L : (weakEquivalences A).Localization ⥤ B :=
    Localization.lift gi.gc.monotone_l.functor hl Q
  let e := Localization.fac gi.gc.monotone_l.functor hl Q
  have hs : l z ≤ l (colimit F') := leOfHom (e.inv.app z ≫ L.map s ≫ e.hom.app _)
  rw [hF'] at hs
  refine le_antisymm (le_inf (gi.gc.monotone_l inf_le_left)
    ((gi.gc.monotone_l inf_le_right).trans (gi.l_u_eq y).le)) (le_trans ?_ hs)
  exact (gi.l_u_eq (l x ⊓ y)).ge.trans (congrArg l gi.gc.u_inf).le

end GaloisModel

/-- For the trivial model structure on a frame, multiplication by every object preserves
homotopy colimits. This is the infinite distributive law. -/
theorem multiplicationPreservesHomotopyColimits_trivialModelStructure {B : Type u}
    [Order.Frame B] [IsLocallyPresentable.{u} B] (y : B) :
    letI := trivialModelStructure B
    MultiplicationPreservesHomotopyColimits.{u} y := by
  let := trivialModelStructure B
  intro J _ F F' _ _ a b h
  have hfib (x : B) : IsFibrant x := (isFibrant_iff _).2 (trivialModelStructure_fibration _ _)
  rw [presentsHomotopyProduct_iff_weakEquivalence, trivialModelStructure_weakEquivalence_iff]
  have hj (j : J) : F.obj j ⊓ y ≤ F'.obj j := by
    let i : F'.obj j ⟶ F.obj j ⨯ y := prod.lift (a.app j) (b.app j)
    have : IsIso i := (trivialModelStructure_weakEquivalence_iff _ i).1 (h j)
    exact (prod_eq_inf (x := F.obj j) (y := y)).ge.trans (leOfHom (CategoryTheory.inv i))
  refine ⟨homOfLE ?_, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rw [prod_eq_inf, colimit_eq_iSup, colimit_eq_iSup, iSup_inf_eq]
  exact iSup_mono hj

/-- A locally presentable model structure on a small category is combinatorial: the classes
themselves are small generating sets. -/
theorem isCombinatorialModelCategory_of_small {C : Type u} [SmallCategory C] [ModelCategory C]
    [IsLocallyPresentable.{u} C] : IsCombinatorialModelCategory.{u} C := by
  have h (W : MorphismProperty C) : IsSmall.{u} W := by
    exact ⟨inferInstance⟩
  have := h (cofibrations C)
  have := h (trivialCofibrations C)
  exact .of_rlp (cofibrations_rlp C) (trivialCofibrations_rlp C)

/-! ### The smallest example -/

/-- The reflection of the Boolean algebra `{⊥, e, y, ⊤}`, where `e = (true, false)` and
`y = (false, true)`, onto the chain `⊥ < y < ⊤`. It sends `e` to `⊤`. -/
@[expose] def reflectToChain (p : Bool × Bool) : Fin 3 :=
  if p.1 then 2 else if p.2 then 1 else 0

/-- The inclusion of the chain `⊥ < y < ⊤` in the Boolean algebra `{⊥, e, y, ⊤}`. -/
@[expose] def chainInclusion (i : Fin 3) : Bool × Bool :=
  (decide (i = 2), decide (1 ≤ i))

/-- The chain is a reflective subposet. -/
def chainReflection : GaloisInsertion reflectToChain chainInclusion :=
  GaloisInsertion.monotoneIntro (by decide) (by decide) (by decide) (by decide)

/-- **HTT Remark A.3.6.7 fails as printed.** There are a Quillen equivalence `F ⊣ G` from `A` to
`B` between combinatorial model categories such that multiplication by every object of `B`
preserves homotopy colimits, and a fibrant object `Y` of `B` such that multiplication by the
fibrant object `G Y` does not preserve homotopy colimits in `A`. Both sentences of the remark
fail for this example. -/
theorem exists_quillenEquivalence_not_multiplicationPreservesHomotopyColimits :
    ∃ (A B : Type) (_ : SmallCategory A) (_ : SmallCategory B) (_ : ModelCategory A)
      (_ : ModelCategory B) (_ : IsLocallyPresentable.{0} A) (_ : IsLocallyPresentable.{0} B)
      (F : A ⥤ B) (G : B ⥤ A) (adj : F ⊣ G) (q : IsQuillenAdjunction adj),
      IsCombinatorialModelCategory.{0} A ∧ IsCombinatorialModelCategory.{0} B ∧
        q.leftDerived.IsEquivalence ∧
        (∀ Y : B, MultiplicationPreservesHomotopyColimits.{0} Y) ∧
        ∃ Y : B, IsFibrant Y ∧ IsFibrant (G.obj Y) ∧
          ¬ MultiplicationPreservesHomotopyColimits.{0} (G.obj Y) := by
  let gc := chainReflection.gc
  -- The category of the poset, not the product category of the two factors.
  let : SmallCategory (Bool × Bool) := Preorder.smallCategory _
  let := GaloisModel.modelStructure gc
  let := trivialModelStructure (Fin 3)
  have hA := HomotopyLeftKanReplacement.isLocallyPresentable_of_finite (Bool × Bool)
  have hB := HomotopyLeftKanReplacement.isLocallyPresentable_of_finite (Fin 3)
  have hY : IsFibrant (1 : Fin 3) :=
    (HomotopicalAlgebra.isFibrant_iff _).2 (trivialModelStructure_fibration _ _)
  refine ⟨Bool × Bool, Fin 3, inferInstance, inferInstance, inferInstance, inferInstance, hA, hB,
    gc.monotone_l.functor, gc.monotone_u.functor, gc.adjunction,
    GaloisModel.isQuillenAdjunction gc, isCombinatorialModelCategory_of_small,
    isCombinatorialModelCategory_of_small, GaloisModel.isEquivalence_leftDerived chainReflection,
    multiplicationPreservesHomotopyColimits_trivialModelStructure, 1, hY,
    (GaloisModel.isFibrant_iff gc _).2
      (congrArg chainInclusion (chainReflection.l_u_eq 1)), fun h ↦ ?_⟩
  have := GaloisModel.map_inf_of_multiplicationPreservesHomotopyColimits chainReflection 1 h
    (true, false)
  revert this
  decide

/-- The first sentence of HTT Remark A.3.6.7, read literally, is false. -/
theorem not_multiplicationPreservesHomotopyColimits_iff_of_quillenEquivalence :
    ¬ ∀ (A B : Type) [SmallCategory A] [SmallCategory B] [ModelCategory A] [ModelCategory B]
      [IsLocallyPresentable.{0} A] [IsLocallyPresentable.{0} B] (F : A ⥤ B) (G : B ⥤ A)
      (adj : F ⊣ G) (q : IsQuillenAdjunction adj), IsCombinatorialModelCategory.{0} A →
      IsCombinatorialModelCategory.{0} B → q.leftDerived.IsEquivalence →
      ∀ Y : B, IsFibrant Y → (MultiplicationPreservesHomotopyColimits.{0} Y ↔
        MultiplicationPreservesHomotopyColimits.{0} (G.obj Y)) := by
  intro h
  obtain ⟨A, B, _, _, _, _, _, _, F, G, adj, q, hA, hB, hq, hmul, Y, hY, _, hGY⟩ :=
    exists_quillenEquivalence_not_multiplicationPreservesHomotopyColimits
  exact hGY ((h A B F G adj q hA hB hq Y hY).1 (hmul Y))

/-- The second sentence of HTT Remark A.3.6.7, read literally, is false: the condition that
multiplication by every fibrant object preserves homotopy colimits is not invariant under
Quillen equivalences. -/
theorem not_forall_multiplicationPreservesHomotopyColimits_iff_of_quillenEquivalence :
    ¬ ∀ (A B : Type) [SmallCategory A] [SmallCategory B] [ModelCategory A] [ModelCategory B]
      [IsLocallyPresentable.{0} A] [IsLocallyPresentable.{0} B] (F : A ⥤ B) (G : B ⥤ A)
      (adj : F ⊣ G) (q : IsQuillenAdjunction adj), IsCombinatorialModelCategory.{0} A →
      IsCombinatorialModelCategory.{0} B → q.leftDerived.IsEquivalence →
      ((∀ Y : B, IsFibrant Y → MultiplicationPreservesHomotopyColimits.{0} Y) ↔
        ∀ X : A, IsFibrant X → MultiplicationPreservesHomotopyColimits.{0} X) := by
  intro h
  obtain ⟨A, B, _, _, _, _, _, _, F, G, adj, q, hA, hB, hq, hmul, Y, _, hY, hGY⟩ :=
    exists_quillenEquivalence_not_multiplicationPreservesHomotopyColimits
  exact hGY ((h A B F G adj q hA hB hq).1 (fun Y _ ↦ hmul Y) _ hY)

end HigherToposTheory
