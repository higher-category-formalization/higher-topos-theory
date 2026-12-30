module

public import HigherToposTheory.Chapter7.CompactContinuousProbes
public import Mathlib.CategoryTheory.ComposableArrows.Basic

/-! # Positive witnesses and sharpness controls for compact continuous discrete actions

We instantiate `HigherToposTheory.CompactContinuousProbes` with concrete positive and negative
controls:
* empty finite continuous actions (`empty_compact`),
* nontransitive finite unions of orbits of mixed cardinalities (`mixedOrbits_compact`) and
  non-monic colimit transitions creating equivariant maps (`collapse_creates_maps`),
* a filtered `ℕ`-indexed diagram with non-injective transitions and no terminal stage separating
  all finite probes from an infinite discrete action (`infinite_fails_shiftDiagram`),
* the non-compact discrete topological group `Multiplicative ℤ`, whose regular transitive
  continuous discrete action is finitely presentable yet infinite
  (`compactness_of_group_essential`). -/

@[expose] public section
open CategoryTheory Limits
namespace HigherToposTheory.CompactContinuousProbes.Examples
open FiniteInvariantStages

section CompactGroupControls

abbrev H := Equiv.Perm Bool
local instance : TopologicalSpace H := ⊥
local instance : DiscreteTopology H := ⟨rfl⟩
local instance : Finite H :=
  Finite.of_injective (fun σ : H => (σ.toFun false, σ.toFun true)) (by
    intro σ τ h; ext b; cases b
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h)

def pack (A : SingleObj H ⥤ Type) : CAct H := ⟨A, by
  intro x; let : TopologicalSpace (Carrier A) := ⊥; exact continuous_of_discreteTopology⟩

def triv (T : Type) : CAct H := pack ((Functor.const (SingleObj H)).obj T)

def twoSheets : SingleObj H ⥤ Type where
  obj _ := Bool
  map σ := ↾fun b : Bool => (show Equiv.Perm Bool from σ).toFun b
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Disjoint union of a free two-point orbit and a fixed singleton orbit. -/
def mixedOrbitsFunctor : SingleObj H ⥤ Type where
  obj _ := Bool ⊕ Unit
  map σ := ↾fun x => Sum.map (fun b => (show Equiv.Perm Bool from σ).toFun b) id x
  map_id _ := by ext x; cases x <;> rfl
  map_comp _ _ := by ext x; cases x <;> rfl

def mixedOrbits : CAct H := pack mixedOrbitsFunctor

theorem mixedOrbits_nontransitive_and_compact :
    (¬ ∃ σ : H, act mixedOrbits.obj σ (Sum.inl false) = Sum.inr ()) ∧
    IsFinitelyPresentable.{0} mixedOrbits ∧
    PreservesFilteredColimits (coyoneda.obj (Opposite.op mixedOrbits)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨σ, h⟩
    change Sum.inl ((show Equiv.Perm Bool from σ).toFun false) = Sum.inr () at h
    nomatch h
  · exact (isFinitelyPresentable_iff_finite mixedOrbits).mpr
      (inferInstance : Finite (Bool ⊕ Unit))
  · exact (preservesFilteredColimits_coyoneda_iff_finite mixedOrbits).mpr
      (inferInstance : Finite (Bool ⊕ Unit))

def collapse : pack twoSheets ⟶ triv Unit :=
  asHom (pack twoSheets) (fun _ => ()) (by intros; rfl)

def collapseDiagram := ComposableArrows.mk₁ collapse

/-- A genuine nontransitive two-point source: stage 0 admits no equivariant map because every
source point is fixed while the target swap has no fixed point, whereas the non-monic transition
identifies the two sheets at stage 1. -/
theorem collapse_creates_maps :
    (¬ Function.Injective (homFn (pack twoSheets) collapse)) ∧
    IsEmpty (triv Bool ⟶ collapseDiagram.obj 0) ∧
    Nonempty (triv Bool ⟶ collapseDiagram.obj 1) ∧
    PreservesColimit collapseDiagram (coyoneda.obj (Opposite.op (triv Bool))) := by
  refine ⟨fun h => Bool.noConfusion (h (a₁ := true) (a₂ := false) rfl),
    ⟨fun h => ?_⟩, ⟨?_⟩, ?_⟩
  · have e := h.hom.naturality_apply (X := SingleObj.star H) (Y := SingleObj.star H)
      (Equiv.swap false true) false
    let y := homFn (triv Bool) h false
    change y = (Equiv.swap false true) y at e
    cases hy : y <;> simp [hy] at e
  · exact asHom (triv Bool) (Y := triv Unit) (fun _ => ()) (by intros; rfl)
  · let : Finite (Carrier (triv Bool).obj) := (inferInstance : Finite Bool)
    exact finite_preserves _ _

/-- The empty continuous action is compact since filtered index categories are nonempty. -/
theorem empty_compact :
    PreservesSmallFilteredProbes (triv Empty) ∧
    IsFinitelyPresentable.{0} (triv Empty) :=
  ⟨(preservesSmallFilteredProbes_iff_finite (triv Empty)).mpr (inferInstance : Finite Empty),
   (isFinitelyPresentable_iff_finite (triv Empty)).mpr (inferInstance : Finite Empty)⟩

/-- Infinitely many singleton orbits fail compactness in `CAct H`. -/
theorem infinite_not_compact :
    ¬ PreservesSmallFilteredProbes (triv ℕ) ∧
    ¬ PreservesFilteredColimits (coyoneda.obj (Opposite.op (triv ℕ))) ∧
    ¬ IsFinitelyPresentable.{0} (triv ℕ) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · let : Finite ℕ := (preservesSmallFilteredProbes_iff_finite (triv ℕ)).mp h
    exact not_finite ℕ
  · let : Finite ℕ := (preservesFilteredColimits_coyoneda_iff_finite (triv ℕ)).mp h
    exact not_finite ℕ
  · let : Finite ℕ := (isFinitelyPresentable_iff_finite (triv ℕ)).mp h
    exact not_finite ℕ

/-- Separating filtered diagram indexed by `ℕ` without a terminal stage, using truncated
subtraction transitions `t ↦ t - (j - i)`. -/
def shiftDiagram : ℕ ⥤ CAct H where
  obj _ := triv ℕ
  map {i j} _ := asHom (triv ℕ) (Y := triv ℕ) (fun (t : ℕ) => t - (j - i)) (by intros; rfl)
  map_id i := by
    apply homFn_inj
    funext t
    change ℕ at t
    change t - (i - i) = t
    omega
  map_comp {i j l} f g := by
    apply homFn_inj
    funext t
    change ℕ at t
    change t - (l - i) = (t - (j - i)) - (l - j)
    have := leOfHom f
    have := leOfHom g
    omega

theorem preserves_shiftDiagram_of_finite (T : Type) [Finite T] :
    PreservesColimit shiftDiagram (coyoneda.obj (Opposite.op (triv T))) := by
  let : Finite (Carrier (triv T).obj) := ‹Finite T›
  exact finite_preserves _ _

def ident : triv ℕ ⟶ shiftDiagram.obj 0 := 𝟙 _
def basept : triv ℕ ⟶ shiftDiagram.obj 0 :=
  asHom _ (Y := triv ℕ) (fun _ => (0 : ℕ)) (by intros; rfl)

theorem differs_at_every_stage (n : ℕ) (f : 0 ⟶ n) :
    ident ≫ shiftDiagram.map f ≠ basept ≫ shiftDiagram.map f := by
  intro e
  have e' := congrArg (fun h : triv ℕ ⟶ shiftDiagram.obj n => homFn _ h (n + 1)) e
  change n + 1 - (n - 0) = 0 - (n - 0) at e'
  omega

theorem equal_in_colimit :
    ident ≫ (internalCocone shiftDiagram).ι.app 0 =
      basept ≫ (internalCocone shiftDiagram).ι.app 0 := by
  apply homFn_inj
  funext t
  change ℕ at t
  let f : (0 : ℕ) ⟶ t := homOfLE (Nat.zero_le t)
  have ht : homFn _ (shiftDiagram.map f) t = homFn _ (shiftDiagram.map f) (0 : ℕ) := by
    change t - (t - 0) = 0 - (t - 0)
    omega
  have e := fun (x : ℕ) =>
    congrArg (fun h : shiftDiagram.obj 0 ⟶ (internalCocone shiftDiagram).pt => homFn _ h x)
      ((internalCocone shiftDiagram).w f)
  exact (e t).symm.trans
    ((congrArg (homFn _ ((internalCocone shiftDiagram).ι.app t)) ht).trans (e 0))

theorem infinite_fails_shiftDiagram :
    ¬ PreservesColimit shiftDiagram (coyoneda.obj (Opposite.op (triv ℕ))) := by
  intro h
  have hcol := isColimitOfPreserves
    (coyoneda.obj (Opposite.op (triv ℕ))) (internalIsColimit shiftDiagram)
  obtain ⟨j, f, e⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff' hcol ident basept).mp equal_in_colimit
  exact differs_at_every_stage j f e

end CompactGroupControls

section NonCompactGroupSharpness

/-- The discrete integer group `Multiplicative ℤ`: a genuine non-compact topological group. -/
abbrev ZGrp := Multiplicative ℤ
local instance : TopologicalSpace ZGrp := ⊥
local instance : DiscreteTopology ZGrp := ⟨rfl⟩

theorem zGrp_isTopologicalGroup : IsTopologicalGroup ZGrp :=
  { continuous_mul := continuous_of_discreteTopology
    continuous_inv := continuous_of_discreteTopology }

theorem zGrp_not_finite : ¬ Finite ZGrp := by
  intro h
  let : Finite ℕ := Finite.of_injective
    (fun n : ℕ => (Multiplicative.ofAdd (n : ℤ) : ZGrp))
    (fun _ _ he => Int.ofNat.inj (Multiplicative.ofAdd.injective he))
  exact not_finite ℕ

theorem zGrp_not_compactSpace : ¬ CompactSpace ZGrp := by
  intro h
  have hfin : (Set.univ : Set ZGrp).Finite := isCompact_univ.finite_of_discrete
  exact zGrp_not_finite (Set.finite_univ_iff.mp hfin)

/-- Left-regular continuous discrete action of `Multiplicative ℤ` on itself. -/
def zRegFunctor : SingleObj ZGrp ⥤ Type where
  obj _ := ZGrp
  map g := ↾fun x : ZGrp => (show ZGrp from g) * x
  map_id _ := by ext x; exact one_mul x
  map_comp f g := by ext x; exact mul_assoc (show ZGrp from g) (show ZGrp from f) x

def zReg : CAct ZGrp := ⟨zRegFunctor, by
  intro _
  let : TopologicalSpace (Carrier zRegFunctor) := ⊥
  exact continuous_of_discreteTopology⟩

theorem zReg_transitive : ∀ x y : Carrier zReg.obj, ∃ g : ZGrp, act zReg.obj g x = y := by
  intro (x : ZGrp) (y : ZGrp)
  exact ⟨y * x⁻¹, inv_mul_cancel_right y x⟩

theorem zReg_not_finite : ¬ Finite (Carrier zReg.obj) :=
  zGrp_not_finite

/-- Equivariant maps out of the free transitive `ℤ`-set `zReg` are represented by evaluation at `1`,
identifying `coyoneda.obj (op zReg)` with `carrierFunctor`. -/
def zRegHomEquiv (Y : CAct ZGrp) : (zReg ⟶ Y) ≃ Carrier Y.obj where
  toFun φ := homFn zReg φ (1 : ZGrp)
  invFun y := asHom zReg (Y := Y) (fun g : ZGrp => act Y.obj g y)
    (fun g x => (CompactOrbitTests.act_mul Y.obj g x y).symm)
  left_inv φ := by
    apply homFn_inj zReg
    funext (x : ZGrp)
    have e := (φ.hom.naturality_apply
      (X := SingleObj.star ZGrp) (Y := SingleObj.star ZGrp) x (1 : ZGrp)).symm
    change act Y.obj x (homFn zReg φ (1 : ZGrp)) = homFn zReg φ (x * (1 : ZGrp)) at e
    rw [mul_one] at e
    exact e
  right_inv y := ConcreteCategory.congr_hom (Y.obj.map_id (SingleObj.star ZGrp)) y

def zRegCoyonedaIso : coyoneda.obj (Opposite.op zReg) ≅ (carrierFunctor (G := ZGrp)) :=
  NatIso.ofComponents (fun Y => (zRegHomEquiv Y).toIso) (by
    intro _ _ _
    ext _
    rfl)

theorem zReg_preservesFilteredColimits :
    PreservesFilteredColimits (coyoneda.obj (Opposite.op zReg)) := by
  refine ⟨fun J _ _ => ⟨fun {E} => ?_⟩⟩
  let : PreservesColimit E (carrierFunctor (G := ZGrp)) := carrierFunctor_preservesColimit E
  exact preservesColimit_of_natIso E zRegCoyonedaIso.symm

theorem zReg_isFinitelyPresentable : IsFinitelyPresentable.{0} zReg :=
  isFinitelyPresentable_iff_preservesFilteredColimits.mpr zReg_preservesFilteredColimits

/-- Compactness of `G` is strictly essential: for the non-compact discrete group `G = ℤ`, the
transitive continuous discrete `G`-set `zReg` is a compact object of `CAct G` whose underlying
carrier is infinite. -/
theorem compactness_of_group_essential :
    ¬ CompactSpace ZGrp ∧
    (∀ x y : Carrier zReg.obj, ∃ g : ZGrp, act zReg.obj g x = y) ∧
    IsFinitelyPresentable.{0} zReg ∧
    PreservesFilteredColimits (coyoneda.obj (Opposite.op zReg)) ∧
    ¬ Finite (Carrier zReg.obj) ∧
    ¬ (PreservesFilteredColimits (coyoneda.obj (Opposite.op zReg)) ↔ Finite (Carrier zReg.obj)) :=
  ⟨zGrp_not_compactSpace, zReg_transitive, zReg_isFinitelyPresentable,
   zReg_preservesFilteredColimits, zReg_not_finite,
   fun h => zReg_not_finite (h.mp zReg_preservesFilteredColimits)⟩

end NonCompactGroupSharpness

end HigherToposTheory.CompactContinuousProbes.Examples
