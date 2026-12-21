module

public import HigherToposTheory.Chapter1.SmallObjectPreservation
public import Mathlib.CategoryTheory.Limits.Comma
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import HigherToposTheory.Chapter1.WeakSaturationMinimality
public import Mathlib.CategoryTheory.Presentable.Comma
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant

@[expose] public section

/-!
# Small lifting tests for the original base weak equivalences

The right factor and lifting-test pattern generalizes the Book's
`AccessibleGeometricEquivalences` to arbitrary small generating classes.
The factorization is the Book's checked A.1.2.5 construction.
-/

open CategoryTheory Limits ConcreteCategory Opposite MorphismProperty HomotopicalAlgebra
open HigherToposTheory

universe w u

namespace HigherToposTheory.EnrichedModel

noncomputable section

variable {V : Type u} [Category.{w} V] {L R : MorphismProperty V}

def rightFactor (d : FunctorialFactorizationData L R) : Arrow V ⥤ Arrow V where
  obj f := Arrow.mk (d.p.app f)
  map m := Arrow.homMk (d.Z.map m) m.right (d.p.naturality m)
  map_id f := Arrow.hom_ext _ _ (d.Z.map_id f) rfl
  map_comp f g := Arrow.hom_ext _ _ (d.Z.map_comp f g) rfl

variable {κ : Cardinal.{w}} [Fact κ.IsRegular]

variable [HasColimitsOfSize.{w,w} V] in
theorem factorizationMiddle_accessible (d : FunctorialFactorizationData L R)
    [h : (factorizationDiagram d).IsCardinalAccessible κ] : d.Z.IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    let := h.preservesColimitOfShape J
    change PreservesColimitsOfShape J
      (factorizationDiagram d ⋙ (evaluation _ _).obj (1 : Fin 3))
    infer_instance

variable [HasColimitsOfSize.{w,w} V] in
theorem rightFactor_accessible (d : FunctorialFactorizationData L R)
    [h : d.Z.IsCardinalAccessible κ] : (rightFactor d).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    let := h.preservesColimitOfShape J
    refine ⟨fun {_} ↦ ⟨fun {c} hc ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
    · exact isColimitOfPreserves d.Z hc
    · change IsColimit (Arrow.rightFunc.mapCocone c)
      exact isColimitOfPreserves (Arrow.rightFunc : Arrow V ⥤ V) hc

def lifts (a : Arrow V) : Arrow V ⥤ Type w :=
  Arrow.leftFunc ⋙ coyoneda.obj (op a.right)

def squares (a : Arrow V) : Arrow V ⥤ Type w :=
  coyoneda.obj (op a)

def liftToSquare (a : Arrow V) : lifts a ⟶ squares a where
  app f := ↾fun x ↦ Arrow.homMk (a.hom ≫ x) (x ≫ f.hom) (Category.assoc _ _ _)
  naturality _ _ m := by
    ext x
    apply Arrow.hom_ext
    · exact (Category.assoc _ _ _).symm
    · exact (Category.assoc _ _ _).trans
        ((congrArg (x ≫ ·) (Arrow.w m)).trans (Category.assoc _ _ _).symm)

theorem liftToSquare_surjective_iff (a f : Arrow V) :
    Function.Surjective ((liftToSquare a).app f) ↔ HasLiftingProperty a.hom f.hom := by
  constructor
  · intro h
    constructor
    intro x y sq
    obtain ⟨l, hl⟩ := h (Arrow.homMk x y sq.w)
    exact CommSq.HasLift.mk' ⟨l, congrArg Arrow.Hom.left hl, congrArg Arrow.Hom.right hl⟩
  · intro h a'
    let sq : CommSq a'.left a.hom f.hom a'.right := ⟨Arrow.w a'⟩
    obtain ⟨l⟩ := (h.sq_hasLift sq).exists_lift
    exact ⟨l.l, Arrow.hom_ext _ _ l.fac_left l.fac_right⟩

variable [HasColimitsOfSize.{w,w} V] in
theorem lifts_accessible (a : Arrow V) [IsCardinalPresentable a.right κ] :
    (lifts a).IsCardinalAccessible κ := by
  exact ⟨fun J _ _ ↦ by
    let : PreservesColimitsOfShape J (coyoneda.obj (op a.right)) :=
      Functor.preservesColimitsOfShape_of_isCardinalAccessible _ κ J
    exact comp_preservesColimitsOfShape Arrow.leftFunc _⟩

variable [HasColimitsOfSize.{w,w} V] in
theorem squares_accessible (a : Arrow V) [IsCardinalPresentable a.left κ]
    [IsCardinalPresentable a.right κ] :
    (squares a).IsCardinalAccessible κ := by
  let : HasCardinalFilteredColimits V κ := ⟨fun _ _ _ ↦ inferInstance⟩
  let : IsCardinalPresentable a κ := by
    cases a with
    | mk X Y f =>
      exact Comma.isCardinalPresentable_mk (F₁ := 𝟭 V) (F₂ := 𝟭 V) f
  exact (inferInstance : IsCardinalPresentable a κ)

section Model

variable [ModelCategory V] (d : FunctorialFactorizationData (trivialCofibrations V) (fibrations V))

theorem weakEquivalence_iff_rightFactor_tests (I : MorphismProperty V)
    (hI : I.rlp = trivialFibrations V) (f : Arrow V) :
    WeakEquivalence f.hom ↔ ∀ a : I.toSet,
      Function.Surjective ((liftToSquare a.val).app ((rightFactor d).obj f)) := by
  let : WeakEquivalence (d.i.app f) := (weakEquivalence_iff _).2 (d.hi f).2
  let : Fibration (d.p.app f) := (fibration_iff _).2 (d.hp f)
  have hW : WeakEquivalence f.hom ↔ WeakEquivalence (d.p.app f) := by
    constructor
    · intro hf
      exact weakEquivalence_of_precomp_of_fac d.fac_app
    · intro hp
      rw [← d.fac_app (f := f)]
      infer_instance
  rw [hW]
  constructor
  · intro hf a
    have hp : I.rlp (d.p.app f) := hI.symm ▸
      ⟨(fibration_iff _).1 inferInstance, (weakEquivalence_iff _).1 hf⟩
    exact (liftToSquare_surjective_iff _ _).2 (hp a.val.hom a.prop)
  · intro h
    have hp : I.rlp (d.p.app f) := fun _ _ i hi ↦
      (liftToSquare_surjective_iff (Arrow.mk i) _).1 (h ⟨Arrow.mk i, hi⟩)
    rw [hI] at hp
    exact (weakEquivalence_iff _).2 hp.2

def arrowToTerminal : V ⥤ Arrow V where
  obj X := Arrow.mk (terminal.from X)
  map f := Arrow.homMk f (𝟙 _) (terminal.hom_ext _ _)
  map_id _ := Arrow.hom_ext _ _ rfl rfl
  map_comp _ _ := Arrow.hom_ext _ _ rfl (Category.id_comp _).symm

theorem arrowToTerminal_accessible : (arrowToTerminal (V := V)).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    let W := (Functor.const V).obj (⊤_ V)
    let : W.IsCardinalAccessible κ := inferInstance
    let := W.preservesColimitsOfShape_of_isCardinalAccessible κ J
    refine ⟨fun {_} ↦ ⟨fun {c} hc ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
    · change IsColimit ((𝟭 V).mapCocone c)
      exact isColimitOfPreserves (𝟭 V) hc
    · change IsColimit (W.mapCocone c)
      exact isColimitOfPreserves W hc

abbrev replacement : V ⥤ V :=
  arrowToTerminal ⋙ d.Z

def toReplacement : 𝟭 V ⟶ replacement d where
  app X := d.i.app (arrowToTerminal.obj X)
  naturality _ _ f := d.i.naturality (arrowToTerminal.map f)

theorem replacement_fibrant (X : V) : IsFibrant ((replacement d).obj X) := by
  let : Fibration (d.p.app (arrowToTerminal.obj X)) :=
    (fibration_iff _).2 (d.hp _)
  exact (isFibrant_iff_of_isTerminal (d.p.app (arrowToTerminal.obj X)) terminalIsTerminal).2
    (inferInstanceAs (Fibration (d.p.app (arrowToTerminal.obj X))))

theorem toReplacement_weakEquivalence (X : V) :
    WeakEquivalence ((toReplacement d).app X) := (weakEquivalence_iff _).2 (d.hi _).2

/-- Accessible functorial trivial-cofibration/fibration factorization using
the specified small class of generating trivial cofibrations. -/
theorem exists_accessibleModelFactorization [IsLocallyPresentable.{w} V]
    (J : MorphismProperty V) [IsSmall.{w} J] (hJ : J.rlp = fibrations V)
    (h₁ : ∀ a : J.toSet, IsCardinalPresentable a.val.left κ)
    (h₂ : ∀ a : J.toSet, IsCardinalPresentable a.val.right κ) :
    ∃ d : FunctorialFactorizationData (trivialCofibrations V) (fibrations V),
      d.Z.IsCardinalAccessible κ := by
  obtain ⟨d, hd⟩ := exists_smallObjectFactorization J
  let : (factorizationDiagram d).IsCardinalAccessible κ := hd κ h₁ h₂
  let d' := d.ofLE (show weakSaturation.{w} J ≤ trivialCofibrations V by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, hJ, fibrations_llp])
    hJ.le
  exact ⟨d', factorizationMiddle_accessible d⟩

end Model

end

end HigherToposTheory.EnrichedModel
