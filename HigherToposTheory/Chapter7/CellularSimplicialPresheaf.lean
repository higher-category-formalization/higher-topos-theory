module

public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter4.FunctorialCofinalPoset
public import Mathlib.Order.Extension.Linear

import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter7.CoveringNervePresheaf
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# The ordered simplicial presheaf construction of HTT 7.1.4.1

[HTT Lemma 7.1.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=716),
April 9, 2017, printed pp. 698–699. The empty ordered subset has initial nerve,
so its inclusion factors over every object. Clause (2) for the empty subset
would force the original poset to have a greatest element.

For nonempty finite subsets, use the ordered total space of the functorial
poset approximations. The stage at an object takes vertices over all objects
above it. Restriction to its fiber is left adjoint to the fiber inclusion
and gives a weak equivalence to the actual value of the input presheaf via
Variant 4.2.3.15. A linear extension of the total-space partial order
gives the ambient ordered simplex. Completion at bottom is the source
pushout along the free presheaf on the least object. This gives principal
supports for nonempty finite subsets and a comparison in the projective
homotopy category. The completion arrow belongs to the weak saturation of the
projective boundary generators. The projective cofibrancy of the stages
would require a cellular presentation starting at the initial presheaf.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The inclusion of the nerve of a subset into the nerve of its ordered ambient set. -/
def orderedSubsetSimplex {V : Type u} [LinearOrder V] (s : Finset V) :
    nerve {v : V // v ∈ s} ⟶ nerve V :=
  nerveMap (show Monotone (Subtype.val : {v : V // v ∈ s} → V) from fun _ _ h ↦ h).functor

/-- The complete simplex on the finite subset occurs at an object when its inclusion
factors through the supplied map from the value of the presheaf. -/
@[expose]
def OrderedSimplexFactors {B : Type u} [PartialOrder B] {V : Type u} [LinearOrder V]
    {G : Bᵒᵖ ⥤ SSet.{u}} (i : G ⟶ (Functor.const Bᵒᵖ).obj (nerve V))
    (s : Finset V) (b : B) : Prop :=
  ∃ f : nerve {v : V // v ∈ s} ⟶ G.obj (op b), f ≫ i.app (op b) = orderedSubsetSimplex s

private def isInitialEmptySimplex (V : Type u) [LinearOrder V] :
    IsInitial (nerve {v : V // v ∈ (∅ : Finset V)}) :=
  IsInitial.ofUniqueHom
    (fun _ ↦
      { app := fun _ ↦ TypeCat.ofHom fun x ↦ (Finset.notMem_empty _ (x.obj 0).property).elim
        naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
          (Finset.notMem_empty _ (x.obj 0).property).elim })
    (fun _ _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      (Finset.notMem_empty _ (x.obj 0).property).elim)

/-- The empty nerve factors through every value of every simplicial presheaf. -/
theorem orderedSimplexFactors_empty {B : Type u} [PartialOrder B] {V : Type u} [LinearOrder V]
    {G : Bᵒᵖ ⥤ SSet.{u}} (i : G ⟶ (Functor.const Bᵒᵖ).obj (nerve V)) (b : B) :
    OrderedSimplexFactors i ∅ b := by
  let h := isInitialEmptySimplex V
  exact ⟨h.to _, h.hom_ext _ _⟩

/-- Principal support for the empty subset is equivalent to the existence of a greatest element. -/
theorem exists_principalSupport_empty_iff {B : Type u} [PartialOrder B]
    {V : Type u} [LinearOrder V] {G : Bᵒᵖ ⥤ SSet.{u}}
    (i : G ⟶ (Functor.const Bᵒᵖ).obj (nerve V)) :
    (∃ b : B, ∀ a : B, a ≤ b ↔ OrderedSimplexFactors i ∅ a) ↔
      ∃ b : B, ∀ a : B, a ≤ b := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, fun a ↦ (hb a).2 (orderedSimplexFactors_empty i a)⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, fun a ↦ ⟨fun _ ↦ orderedSimplexFactors_empty i a, fun _ ↦ hb a⟩⟩

/-- The finite-subset clause with the empty subset included fails over the natural numbers. -/
theorem not_exists_principalSupport_allFinsets_nat {V : Type} [LinearOrder V]
    {G : ℕᵒᵖ ⥤ SSet} (i : G ⟶ (Functor.const ℕᵒᵖ).obj (nerve V)) :
    ¬ ∀ s : Finset V, ∃ b : ℕ, ∀ a : ℕ, a ≤ b ↔ OrderedSimplexFactors i s a := by
  intro h
  obtain ⟨b, hb⟩ := (exists_principalSupport_empty_iff i).1 (h ∅)
  exact Nat.not_succ_le_self b (hb (b + 1))

end HigherToposTheory

namespace HigherToposTheory.CellularPresheaf

noncomputable section

variable {B : Type u} [PartialOrder B]

/-- The ordered total space of a presheaf of partial orders. -/
structure Total (P : Bᵒᵖ ⥤ PartOrd.{u}) where
  base : B
  fiber : P.obj (op base)

variable (P : Bᵒᵖ ⥤ PartOrd.{u})

/-- The monotone restriction map in the original diagram. -/
@[expose]
def restrict {a b : B} (h : b ≤ a) :
    P.obj (op a) →o P.obj (op b) :=
  (P.map (homOfLE h).op).hom

theorem restrict_refl (b : B) (x : P.obj (op b)) :
    restrict P le_rfl x = x := by
  simp [restrict]

private theorem restrict_trans {a b c : B} (h : b ≤ a) (k : c ≤ b) (x : P.obj (op a)) :
    restrict P (k.trans h) x = restrict P k (restrict P h x) := by
  rw [restrict, show (homOfLE (k.trans h)).op = (homOfLE h).op ≫ (homOfLE k).op from rfl,
    P.map_comp]
  rfl

instance : PartialOrder (Total P) where
  le x y := ∃ h : y.base ≤ x.base, restrict P h x.fiber ≤ y.fiber
  le_refl x := ⟨le_rfl, (restrict_refl P x.base x.fiber).le⟩
  le_trans x y z := by
    rintro ⟨h, hxy⟩ ⟨k, hyz⟩
    exact ⟨k.trans h, by
      rw [restrict_trans P h k]
      exact ((restrict P k).monotone hxy).trans hyz⟩
  le_antisymm x y := by
    rintro ⟨h, hxy⟩ ⟨k, hyx⟩
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    dsimp at h k hxy hyx
    obtain rfl : b = a := h.antisymm k
    rw [restrict_refl] at hxy hyx
    cases hxy.antisymm hyx
    rfl

/-- The resolution over an object uses all total-space vertices over objects above it. -/
abbrev Stage (b : B) := {x : Total P // b ≤ x.base}

abbrev stagePresheaf : Bᵒᵖ ⥤ PartOrd.{u} where
  obj b := PartOrd.of (Stage P b.unop)
  map f := PartOrd.ofHom
    { toFun := fun x ↦ ⟨x.val, (le_of_op_hom f).trans x.property⟩
      monotone' := fun _ _ h ↦ h }

def stageToFiber (b : B) : Stage P b →o P.obj (op b) where
  toFun x := restrict P x.property x.val.fiber
  monotone' := by
    rintro x y ⟨h, hxy⟩
    change restrict P x.property x.val.fiber ≤ restrict P y.property y.val.fiber
    rw [restrict_trans P h y.property]
    exact (restrict P y.property).monotone hxy

def fiberToStage (b : B) : P.obj (op b) →o Stage P b where
  toFun x := ⟨⟨b, x⟩, le_rfl⟩
  monotone' := fun x y h ↦ ⟨le_rfl, by simpa only [restrict_refl] using h⟩

theorem stageToFiber_gc (b : B) :
    GaloisConnection (stageToFiber P b) (fiberToStage P b) := by
  intro x y
  change restrict P x.property x.val.fiber ≤ y ↔
    (∃ h : b ≤ x.val.base, restrict P h x.val.fiber ≤ y)
  exact ⟨fun h ↦ ⟨x.property, h⟩, fun ⟨_, h⟩ ↦ h⟩

def stageToDiagram : stagePresheaf P ⟶ P where
  app b := PartOrd.ofHom (stageToFiber P b.unop)
  naturality a b f := by
    apply PartOrd.ext
    intro x
    change restrict P ((le_of_op_hom f).trans x.property) x.val.fiber =
      (P.map f).hom (restrict P x.property x.val.fiber)
    rw [restrict_trans P x.property (le_of_op_hom f)]
    exact congrArg (fun f' : op a.unop ⟶ op b.unop ↦
      (P.map f').hom (restrict P x.property x.val.fiber)) (Subsingleton.elim _ _)

/-- The pointwise nerve of the stage diagram. -/
abbrev stages := stagePresheaf P ⋙ PartOrd.nerveFunctor

variable (F : Bᵒᵖ ⥤ SSet.{u})

abbrev approximation := F ⋙ cofinalPosetFunctor

/-- The comparison uses the actual restriction maps of the given simplicial presheaf. -/
def stageComparison : stages (approximation F) ⟶ F :=
  (Functor.whiskerRight (stageToDiagram (approximation F)) PartOrd.nerveFunctor) ≫
    Functor.whiskerLeft F cofinalPosetToSSetNatTrans

theorem stageComparison_weakEquivalences :
    simplicialGeometricWeakEquivalences.functorCategory Bᵒᵖ (stageComparison F) := by
  intro b
  change simplicialGeometricWeakEquivalences
    (nerveMap (stageToFiber (approximation F) b.unop).monotone.functor ≫
      cofinalPosetToSSet (F.obj b))
  have h₁ := simplicialGeometricWeakEquivalences_nerveMap_left_of_adjunction
    (stageToFiber_gc (approximation F) b.unop).adjunction
  have h₂ := simplicialGeometricWeakEquivalences_of_isCofinal
    (isCofinal_cofinalPosetToSSet (F.obj b))
  exact (simplicialGeometricWeakEquivalences.comp_mem _ _ h₁ h₂)

variable [OrderBot B]

abbrev Vertex := LinearExtension (Total P)

def stageToVertex (b : B) : Stage P b →o Vertex P where
  toFun x := toLinearExtension x.val
  monotone' := fun _ _ h ↦ toLinearExtension.monotone h

def stageInclusion : stages P ⟶ (Functor.const Bᵒᵖ).obj (nerve (Vertex P)) where
  app b := nerveMap (stageToVertex P b.unop).monotone.functor
  naturality a b f := by
    rfl

instance (b : Bᵒᵖ) : Mono ((stageInclusion P).app b) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [CategoryTheory.mono_iff_injective]
  intro x y h
  have hv (j : Fin (n.unop.len + 1)) : x.obj j = y.obj j := by
    apply Subtype.ext
    exact congrArg (fun z : ComposableArrows (Vertex P) n.unop.len ↦
      (show Total P from z.obj j)) h
  exact Functor.ext_of_iso (NatIso.ofComponents (fun j ↦ eqToIso (hv j))
    (fun _ ↦ Subsingleton.elim _ _)) hv

open Classical in
/-- At bottom the model is the entire ambient nerve. Elsewhere it is the stage nerve. -/
def completedSubcomplex (b : Bᵒᵖ) : (nerve (Vertex P)).Subcomplex :=
  if b.unop = ⊥ then ⊤ else Subcomplex.range ((stageInclusion P).app b)

theorem stage_range_le_completed (b : Bᵒᵖ) :
    Subcomplex.range ((stageInclusion P).app b) ≤ completedSubcomplex P b := by
  classical
  unfold completedSubcomplex
  split <;> simp

private theorem completed_mono {a b : Bᵒᵖ} (f : a ⟶ b) :
    completedSubcomplex P a ≤ completedSubcomplex P b := by
  classical
  by_cases hb : b.unop = ⊥
  · simp [completedSubcomplex, hb]
  have ha : a.unop ≠ ⊥ := fun h ↦ hb (le_bot_iff.mp (h ▸ le_of_op_hom f))
  simp only [completedSubcomplex, ha, hb, ite_false]
  intro n x hx
  obtain ⟨y, rfl⟩ := hx
  refine ⟨((stages P).map f).app n y, ?_⟩
  have eq : (stages P).map f ≫ (stageInclusion P).app b = (stageInclusion P).app a :=
    (stageInclusion P).naturality f
  exact congr($(eq).app n y)

def completed : Bᵒᵖ ⥤ SSet.{u} where
  obj b := completedSubcomplex P b
  map f := Subcomplex.homOfLE (completed_mono P f)

def completedInclusion : completed P ⟶ (Functor.const Bᵒᵖ).obj (nerve (Vertex P)) where
  app b := (completedSubcomplex P b).ι
  naturality _ _ f := by simp [completed]

instance : Mono (completedInclusion P) :=
  by
    let (b : Bᵒᵖ) : Mono ((completedInclusion P).app b) :=
      inferInstanceAs (Mono (completedSubcomplex P b).ι)
    exact NatTrans.mono_of_mono_app _

def stageToCompleted : stages P ⟶ completed P where
  app b := Subcomplex.lift ((stageInclusion P).app b) (stage_range_le_completed P b)
  naturality a b f := by
    apply (cancel_mono ((completedInclusion P).app b)).mp
    change ((stages P).map f ≫ Subcomplex.lift _ (stage_range_le_completed P b)) ≫ _ =
      (Subcomplex.lift _ (stage_range_le_completed P a) ≫
        Subcomplex.homOfLE (completed_mono P f)) ≫ _
    rw [show (completedInclusion P).app b = (completedSubcomplex P b).ι from rfl]
    simp only [Category.assoc, Subcomplex.lift_ι, Subcomplex.homOfLE_ι]
    exact (stageInclusion P).naturality f

@[reassoc]
theorem stageToCompleted_inclusion :
    stageToCompleted P ≫ completedInclusion P = stageInclusion P :=
  NatTrans.ext (funext fun b ↦ Subcomplex.lift_ι _ (stage_range_le_completed P b))

theorem stageToCompleted_isIso {b : Bᵒᵖ} (h : b.unop ≠ ⊥) :
    IsIso ((stageToCompleted P).app b) := by
  classical
  have e : completedSubcomplex P b = Subcomplex.range ((stageInclusion P).app b) :=
    ite_eq_right h
  have he : (stageToCompleted P).app b ≫ (Subcomplex.eqToIso e).hom =
      Subcomplex.toRange ((stageInclusion P).app b) := by
    apply (cancel_mono ((Subcomplex.range ((stageInclusion P).app b)).ι)).mp
    change (Subcomplex.lift _ (stage_range_le_completed P b) ≫ Subcomplex.homOfLE e.le) ≫ _ =
      Subcomplex.toRange ((stageInclusion P).app b) ≫ _
    simp only [Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.lift_ι, Subcomplex.toRange_ι]
  let iso := Subcomplex.eqToIso e
  have eq := (Iso.eq_comp_inv iso).2 he
  rw [eq]
  exact IsIso.comp_isIso' (inferInstanceAs (IsIso (Subcomplex.toRange
    ((stageInclusion P).app b)))) iso.isIso_inv

private def fromVertex (v : Vertex P) : Total P := v

/-- The base object of an ambient vertex. -/
@[expose]
def vertexBase (v : Vertex P) : B := (show Total P from v).base

omit [OrderBot B] in
@[simp]
theorem vertexBase_toLinearExtension (x : Total P) :
    vertexBase P (toLinearExtension x) = x.base := rfl

omit [OrderBot B] in
/-- A simplex in the total-space nerve has support at the base of its last vertex.
The preimage condition uses the actual stage inclusion into the linear extension. -/
theorem stage_simplex_support {n : SimplexCategoryᵒᵖ} (σ : (nerve (Total P)).obj n) (b : B) :
    b ≤ (σ.obj (Fin.last n.unop.len)).base ↔
      ∃ τ : ((stages P).obj (op b)).obj n, ((stageInclusion P).app (op b)).app n τ =
        (nerveMap (toLinearExtension (α := Total P)).monotone.functor).app n σ := by
  constructor
  · intro h
    let τ : Fin (n.unop.len + 1) →o Stage P b :=
      { toFun := fun j ↦ ⟨σ.obj j, h.trans (leOfHom (σ.map (homOfLE (Fin.le_last j)))).choose⟩
        monotone' := fun _ _ hjk ↦ leOfHom (σ.map (homOfLE hjk)) }
    refine ⟨τ.monotone.functor, ?_⟩
    exact Functor.ext_of_iso (NatIso.ofComponents (fun _ ↦ Iso.refl _)) (fun _ ↦ rfl)
  · rintro ⟨τ, hτ⟩
    let j := Fin.last n.unop.len
    have he := congrArg (fun t : (nerve (Vertex P)).obj n ↦ vertexBase P (t.obj j)) hτ
    change (τ.obj j).val.base = (σ.obj j).base at he
    exact he ▸ (τ.obj j).property

omit [OrderBot B] in
private theorem stage_factors_iff (b : B) (s : Finset (Vertex P)) :
    OrderedSimplexFactors (stageInclusion P) s b ↔
      (Monotone (fun x : {v : Vertex P // v ∈ s} ↦ fromVertex P x.val)) ∧
        ∀ v ∈ s, b ≤ vertexBase P v := by
  constructor
  · rintro ⟨f, hf⟩
    let g : {v : Vertex P // v ∈ s} ⥤ Stage P b :=
      (nerveFunctor.fullyfaithful.preimage (X := Cat.of _) (Y := Cat.of _) f).toFunctor
    have hgf : nerveMap g = f :=
      nerveFunctor.fullyfaithful.map_preimage (X := Cat.of _) (Y := Cat.of _) f
    have hvertices (x : {v : Vertex P // v ∈ s}) : (g.obj x).val = fromVertex P x.val := by
      have h := (congrArg (fun k : nerve {v : Vertex P // v ∈ s} ⟶ nerve (Vertex P) ↦
        (k.app (op ⦋0⦌) (ComposableArrows.mk₀ x)).obj 0) (hgf ▸ hf))
      exact h
    refine ⟨fun x y hxy ↦ ?_, fun v hv ↦ ?_⟩
    · change fromVertex P x.val ≤ fromVertex P y.val
      rw [← hvertices x, ← hvertices y]
      exact leOfHom (g.map (homOfLE hxy))
    · change b ≤ (fromVertex P (⟨v, hv⟩ : {v : Vertex P // v ∈ s}).val).base
      rw [← hvertices ⟨v, hv⟩]
      exact (g.obj ⟨v, hv⟩).property
  · rintro ⟨hmono, hbase⟩
    let h : {v : Vertex P // v ∈ s} →o Stage P b :=
      { toFun := fun v ↦ ⟨v.val, hbase v.val v.property⟩
        monotone' := hmono }
    refine ⟨nerveMap h.monotone.functor, ?_⟩
    rfl

private theorem completed_factors_iff_of_ne_bot (b : B) (h : b ≠ ⊥)
    (s : Finset (Vertex P)) :
    OrderedSimplexFactors (completedInclusion P) s b ↔
      OrderedSimplexFactors (stageInclusion P) s b := by
  have he : (stageToCompleted P).app (op b) ≫ (completedInclusion P).app (op b) =
      (stageInclusion P).app (op b) := congr($(stageToCompleted_inclusion P).app (op b))
  let hIso := stageToCompleted_isIso P (b := op b) h
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f ≫ inv ((stageToCompleted P).app (op b)), by
      rw [Category.assoc, ← he, IsIso.inv_hom_id_assoc, hf]⟩
  · rintro ⟨f, hf⟩
    exact ⟨f ≫ (stageToCompleted P).app (op b), by rw [Category.assoc, he, hf]⟩

private theorem completed_factors_bot (s : Finset (Vertex P)) :
    OrderedSimplexFactors (completedInclusion P) s (⊥ : B) := by
  refine ⟨Subcomplex.lift (orderedSubsetSimplex s) ?_, ?_⟩
  · classical
    simp [completedSubcomplex]
  · rfl

/-- Each nonempty finite simplex has principal support along the actual inclusion. -/
theorem completed_principalSupport (s : Finset (Vertex P)) (hs : s.Nonempty) :
    ∃ b : B, ∀ a : B, a ≤ b ↔ OrderedSimplexFactors (completedInclusion P) s a := by
  classical
  by_cases hc : Monotone (fun x : {v : Vertex P // v ∈ s} ↦ fromVertex P x.val)
  · let m := s.max' hs
    have hm : m ∈ s := Finset.max'_mem s hs
    refine ⟨vertexBase P m, fun a ↦ ?_⟩
    by_cases ha : a = ⊥
    · exact ⟨fun _ ↦ ha.symm ▸ completed_factors_bot P s, fun _ ↦ ha.symm ▸ bot_le⟩
    rw [completed_factors_iff_of_ne_bot P a ha, stage_factors_iff, and_iff_right hc]
    refine ⟨fun h v hv ↦ h.trans ?_, fun h ↦ h m hm⟩
    obtain ⟨hbase, _⟩ := hc (a := ⟨v, hv⟩) (b := ⟨m, hm⟩) (Finset.le_max' s v hv)
    exact hbase
  · refine ⟨⊥, fun a ↦ ?_⟩
    by_cases ha : a = ⊥
    · exact ⟨fun _ ↦ ha.symm ▸ completed_factors_bot P s, fun _ ↦ ha.le⟩
    rw [completed_factors_iff_of_ne_bot P a ha, stage_factors_iff]
    exact ⟨fun h ↦ (ha (le_bot_iff.mp h)).elim, fun h ↦ False.elim (hc h.1)⟩

/-- The complete simplex on a single vertex is supported at its base object. -/
theorem completed_singleton_support (v : Vertex P) (b : B) :
    b ≤ vertexBase P v ↔ OrderedSimplexFactors (completedInclusion P) {v} b := by
  classical
  by_cases hb : b = ⊥
  · subst b
    exact ⟨fun _ ↦ completed_factors_bot P {v}, fun _ ↦ bot_le⟩
  rw [completed_factors_iff_of_ne_bot P b hb, stage_factors_iff]
  have hm : Monotone (fun x : {x : Vertex P // x ∈ ({v} : Finset (Vertex P))} ↦
      fromVertex P x.val) := by
    intro x y _
    have he : x.val = y.val := (Finset.mem_singleton.1 x.property).trans
      (Finset.mem_singleton.1 y.property).symm
    exact le_of_eq (congrArg (fromVertex P) he)
  simp [hm]

/-- The completed model has principal support on all finite subsets exactly when
the base has a greatest element. -/
theorem completed_allFinsets_iff :
    (∀ s : Finset (Vertex P), ∃ b : B, ∀ a : B,
      a ≤ b ↔ OrderedSimplexFactors (completedInclusion P) s a) ↔
    ∃ b : B, ∀ a : B, a ≤ b := by
  constructor
  · intro h
    exact (exists_principalSupport_empty_iff (completedInclusion P)).1 (h ∅)
  · intro h s
    by_cases hs : s.Nonempty
    · exact completed_principalSupport P s hs
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
      exact (exists_principalSupport_empty_iff (completedInclusion P)).2 h

/-- The completed presheaf is the whole ambient simplex at the least object. -/
def completedBottomIso : (completed P).obj (op (⊥ : B)) ≅ nerve (Vertex P) := by
  classical
  exact Subcomplex.eqToIso (show completedSubcomplex P (op (⊥ : B)) = ⊤ by
    simp [completedSubcomplex]) ≪≫ Subcomplex.topIso _

@[simp]
theorem completedBottomIso_hom :
    (completedBottomIso P).hom = (completedInclusion P).app (op (⊥ : B)) := by
  rfl

theorem stageToCompleted_weakEquivalences
    (hF : IsWeaklyContractible (F.obj (op (⊥ : B)))) :
    simplicialGeometricWeakEquivalences.functorCategory Bᵒᵖ
      (stageToCompleted (approximation F)) := by
  intro b
  by_cases hb : b.unop = ⊥
  · obtain rfl : b = op (⊥ : B) := unop_injective hb
    have hs : IsWeaklyContractible ((stages (approximation F)).obj (op (⊥ : B))) :=
      (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
        (stageComparison_weakEquivalences F (op (⊥ : B)))).2 hF
    obtain ⟨v⟩ := hs.nonempty
    let : Nonempty (Vertex (approximation F)) := ⟨toLinearExtension (v.obj 0).val⟩
    have hv : IsWeaklyContractible (nerve (Vertex (approximation F))) :=
      isWeaklyContractible_orderedSimplex
    exact simplicialGeometricWeakEquivalences_of_isWeaklyContractible _ hs
      ((isWeaklyContractible_iff_of_iso (completedBottomIso (approximation F))).2 hv)
  · have := stageToCompleted_isIso (approximation F) hb
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    exact Functor.map_isIso _ _

open HomotopicalAlgebra

/-- The weak equivalence zigzag induces an isomorphism with the supplied presheaf
in the localization of the original projective model category. -/
def completedHomotopyIso (hF : IsWeaklyContractible (F.obj (op (⊥ : B)))) :
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    (weakEquivalences (Bᵒᵖ ⥤ SSet.{u})).Q.obj (completed (approximation F)) ≅
      (weakEquivalences (Bᵒᵖ ⥤ SSet.{u})).Q.obj F := by
  letI := projectiveKanQuillenModelCategory Bᵒᵖ
  let W := weakEquivalences (Bᵒᵖ ⥤ SSet.{u})
  have hW : W = simplicialGeometricWeakEquivalences.functorCategory Bᵒᵖ :=
    projectiveKanQuillenModelCategory_geometricWeakEquivalences Bᵒᵖ
  exact (Localization.isoOfHom W.Q W _ (hW.symm ▸ stageToCompleted_weakEquivalences F hF)).symm ≪≫
    Localization.isoOfHom W.Q W _ (hW.symm ▸ stageComparison_weakEquivalences F)

/-- Free simplicial presheaves on the least object, formed using evaluation's left adjoint. -/
abbrev freeAtBottom : SSet.{u} ⥤ (Bᵒᵖ ⥤ SSet.{u}) :=
  evaluationLeftAdjoint SSet.{u} (op (⊥ : B))

/-- The adjunction between the free presheaf on the least object and evaluation there. -/
abbrev adjBottom : freeAtBottom (B := B) ⊣ (evaluation Bᵒᵖ SSet.{u}).obj (op ⊥) :=
  evaluationAdjunctionRight _ _

def freeBottomComparison :
    (freeAtBottom (B := B)).obj (nerve (Vertex P)) ⟶ completed P :=
  adjBottom.homEquiv _ _ |>.symm (completedBottomIso P).inv

private theorem bottomSquareComm :
    (freeAtBottom (B := B)).map ((stageInclusion P).app (op ⊥)) ≫ freeBottomComparison P =
      adjBottom.counit.app (stages P) ≫ stageToCompleted P := by
  let adj := adjBottom (B := B)
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  change _ ≫ (adj.homEquiv _ _) ((adj.homEquiv _ _).symm _) = _
  rw [Equiv.apply_symm_apply]
  have h := congr($(stageToCompleted_inclusion P).app (op (⊥ : B)))
  have hc : (adj.homEquiv _ _ ) (adj.counit.app (stages P)) = 𝟙 _ :=
    by
      rw [Adjunction.homEquiv_unit, adj.right_triangle_components]
  change (stageInclusion P).app (op ⊥) ≫ (completedBottomIso P).inv =
    (adj.homEquiv _ _) (adj.counit.app (stages P)) ≫ (stageToCompleted P).app (op ⊥)
  rw [hc]
  rw [Category.id_comp, Iso.comp_inv_eq, completedBottomIso_hom]
  exact h.symm

private theorem freeAtBottom_isInitial {b : Bᵒᵖ} (hb : b.unop ≠ ⊥) (X : SSet.{u}) :
    Nonempty (IsInitial (((freeAtBottom (B := B)).obj X).obj b)) := by
  have : IsEmpty (op (⊥ : B) ⟶ b) := ⟨fun f ↦ hb (le_bot_iff.mp (le_of_op_hom f))⟩
  refine ⟨IsInitial.ofUniqueHom (fun Y ↦ Sigma.desc (fun f ↦ isEmptyElim f)) ?_⟩
  intro Y f
  apply Sigma.hom_ext
  intro j
  exact isEmptyElim j

private theorem freeAtBottom_unit_isIso (X : SSet.{u}) :
    IsIso ((adjBottom (B := B)).unit.app X) := by
  let : Unique (op (⊥ : B) ⟶ op (⊥ : B)) := uniqueOfSubsingleton (𝟙 _)
  let e := coproductUniqueIso (fun _ : op (⊥ : B) ⟶ op (⊥ : B) ↦ X)
  change IsIso (Sigma.ι (fun _ : op (⊥ : B) ⟶ op (⊥ : B) ↦ X) (𝟙 _))
  have eq : (𝟙 (op (⊥ : B))) = (default : op (⊥ : B) ⟶ op (⊥ : B)) := Subsingleton.elim _ _
  rw [eq]
  exact e.isIso_inv

private theorem freeAtBottom_adjunct_isIso {G : Bᵒᵖ ⥤ SSet.{u}} {X : SSet.{u}}
    (f : (freeAtBottom (B := B)).obj X ⟶ G)
    (h : IsIso ((adjBottom (B := B)).homEquiv _ _ f)) :
    IsIso (f.app (op (⊥ : B))) := by
  rw [Adjunction.homEquiv_unit] at h
  let hUnit := freeAtBottom_unit_isIso (B := B) X
  let hComp : IsIso ((adjBottom (B := B)).unit.app X ≫ f.app (op (⊥ : B))) := h
  exact IsIso.of_isIso_comp_left ((adjBottom (B := B)).unit.app X) (f.app (op (⊥ : B)))

private theorem freeBottomComparison_isIso :
    IsIso ((freeBottomComparison P).app (op (⊥ : B))) := by
  apply freeAtBottom_adjunct_isIso (B := B) (freeBottomComparison P)
  let e := (adjBottom (B := B)).homEquiv (nerve (Vertex P)) (completed P)
  have he : e (freeBottomComparison P) = (completedBottomIso P).inv :=
    e.apply_symm_apply _
  change IsIso (e (freeBottomComparison P))
  rw [he]
  exact (completedBottomIso P).isIso_inv

/-- Completing the bottom value is the pushout along the free presheaf on that object. -/
theorem completed_bottom_pushout :
    IsPushout ((freeAtBottom (B := B)).map ((stageInclusion P).app (op ⊥)))
      (adjBottom.counit.app (stages P)) (freeBottomComparison P) (stageToCompleted P) := by
  let top := (freeAtBottom (B := B)).map ((stageInclusion P).app (op ⊥))
  let left := adjBottom.counit.app (stages P)
  let right := freeBottomComparison P
  refine ⟨⟨bottomSquareComm P⟩, ⟨evaluationJointlyReflectsColimits _ fun b ↦ ?_⟩⟩
  apply (isColimitMapCoconePushoutCoconeEquiv _ _).2
  have h : CommSq (top.app b) (left.app b) (right.app b) ((stageToCompleted P).app b) :=
    ⟨congr($(bottomSquareComm P).app b)⟩
  refine (show IsPushout (top.app b) (left.app b) (right.app b)
    ((stageToCompleted P).app b) from ?_).isColimit
  by_cases hb : b.unop = ⊥
  · obtain rfl : b = op (⊥ : B) := unop_injective hb
    have hi : IsIso (left.app (op (⊥ : B))) := by
      apply freeAtBottom_adjunct_isIso (B := B) left
      change IsIso ((adjBottom (B := B)).homEquiv _ _ (adjBottom.counit.app (stages P)))
      rw [Adjunction.homEquiv_unit, (adjBottom (B := B)).right_triangle_components]
      infer_instance
    have hj : IsIso (right.app (op (⊥ : B))) := freeBottomComparison_isIso P
    exact IsPushout.of_vert_isIso h
  · have hi : IsIso (top.app b) := by
      obtain ⟨hx⟩ := freeAtBottom_isInitial hb ((stages P).obj (op (⊥ : B)))
      obtain ⟨hy⟩ := freeAtBottom_isInitial hb (nerve (Vertex P))
      rw [hx.hom_ext (top.app b) (hx.uniqueUpToIso hy).hom]
      infer_instance
    have hj := stageToCompleted_isIso P hb
    exact IsPushout.of_horiz_isIso h

open MorphismProperty

omit [OrderBot B] in
private theorem free_map_mem_weakSaturation {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] (b : Bᵒᵖ) :
    weakSaturation.{u} (projectiveGenerators Bᵒᵖ SSet.modelCategoryQuillen.I)
      ((evaluationLeftAdjoint SSet.{u} b).map i) := by
  let := kanQuillenModelCategory.{u}
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsLocallyPresentable.{u} (Bᵒᵖ ⥤ SSet.{u}) := projectiveDiagram_isLocallyPresentable _ _
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, projectiveGenerators_rlp,
    ← rlp_monomorphisms]
  intro U V p hp
  exact ((evaluationAdjunctionRight SSet.{u} b).hasLiftingProperty_iff i p).2
    (hp b i (show monomorphisms SSet.{u} i from inferInstance))

/-- The bottom completion map is a pushout of a free boundary-generated map. -/
theorem stageToCompleted_mem_weakSaturation :
    weakSaturation.{u} (projectiveGenerators Bᵒᵖ SSet.modelCategoryQuillen.I)
      (stageToCompleted P) :=
  (weakSaturation.{u} (projectiveGenerators Bᵒᵖ SSet.modelCategoryQuillen.I)).of_isPushout
    (completed_bottom_pushout P).flip
    (free_map_mem_weakSaturation ((stageInclusion P).app (op ⊥)) _)

/-- The bottom completion map is a projective cofibration in the mounted model structure. -/
theorem stageToCompleted_projectiveCofibration :
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    Cofibration (stageToCompleted P) := by
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  apply (cofibration_iff _).2
  rw [projectiveKanQuillenModelCategory_cofibrations]
  intro X Y f hf
  apply (weakSaturation_le_llp_rlp _ _ (stageToCompleted_mem_weakSaturation P)) f
  rw [projectiveGenerators_rlp, ← rlp_monomorphisms]
  intro b A C i hi
  have hfib : Fibration (f.app b) := (fibration_iff _).2 (hf.1 b)
  have hweak : WeakEquivalence (f.app b) := (weakEquivalence_iff _).2 (hf.2 b)
  have hcof : Cofibration i := (SSet.modelCategoryQuillen.cofibration_iff _).2 hi
  infer_instance

end

end HigherToposTheory.CellularPresheaf
