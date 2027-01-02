module

public import HigherToposTheory.Chapter2.NerveLeftFibrations
public import HigherToposTheory.Chapter3.LeftFibrationMappingEquivalence
public import HigherToposTheory.Chapter5.ConstantDiagramUndercategories
import all HigherToposTheory.Chapter5.ConstantDiagramUndercategories
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Basic

/-!
# Cyclic prime-power diagonal induction for the Wieland site

A surjective group homomorphism `f : G →* H` induces a functor
`SingleObj.mapHom G H f` that is cofibered in groupoids, so its nerve map is a
left fibration whose literal strict vertex fiber over every vertex of
`nerve (SingleObj H)` is isomorphic to `nerve (SingleObj f.ker)`.

Specializing to the standard surjective cyclic prime-power reductions
`ZMod (p ^ (r + 1)) → ZMod (p ^ r)`, the kernel is cyclic of order `p`.
Applying `hasSimplicialHomotopyInverse_pre_of_surjective_of_kerEquiv`
inductively reduces the constant-diagram geometric weak equivalence for
`nerve (SingleObj (Multiplicative (ZMod (p ^ d))))` (all `d : ℕ`) to the
prime-order case `nerve (SingleObj (Multiplicative (ZMod p)))`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.FunctorAccessibility
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.WielandProfiniteSite

noncomputable section

section GroupHomNerve

/-- Any surjective group homomorphism induces a functor between single-object
categories that is cofibered in groupoids. -/
theorem cofiberedInGroupoids_singleObj_mapHom {G H : Type u} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) :
    CofiberedInGroupoids (SingleObj.mapHom G H f) := by
  constructor
  · intro x y m
    obtain ⟨g, hg⟩ := hf m
    refine ⟨SingleObj.star G, g, rfl, ?_⟩
    simpa [SingleObj.mapHom] using hg
  · intro x y a z
    constructor
    · intro k₁ k₂ he
      have hcomp : a ≫ k₁ = a ≫ k₂ := congrArg (fun p => p.val.1) he
      rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul] at hcomp
      exact mul_right_cancel hcomp
    · rintro ⟨⟨g, h⟩, hh⟩
      let k : y ⟶ z := (g : G) * (a : G)⁻¹
      have hak : a ≫ k = g := by
        change ((g : G) * (a : G)⁻¹) * (a : G) = (g : G)
        rw [mul_assoc, inv_mul_cancel, mul_one]
      have hfk : (SingleObj.mapHom G H f).map k = h := by
        have h1 : (SingleObj.mapHom G H f).map a ≫ (SingleObj.mapHom G H f).map k =
            (SingleObj.mapHom G H f).map a ≫ h := by
          rw [← Functor.map_comp, hak, hh]
        rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul] at h1
        exact mul_right_cancel h1
      exact ⟨k, Subtype.ext (Prod.ext hak hfk)⟩

/-- The nerve of a surjective group homomorphism is a left fibration. -/
theorem isLeftFibration_nerveMap_singleObj_mapHom {G H : Type u} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) :
    IsLeftFibration (nerveMap (SingleObj.mapHom G H f)) :=
  (cofiberedInGroupoids_iff_isLeftFibration_nerveMap _).1
    (cofiberedInGroupoids_singleObj_mapHom f hf)

/-- The nerve of a surjective group homomorphism lies in `leftFibrations`. -/
theorem leftFibrations_nerveMap_singleObj_mapHom {G H : Type u} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) :
    leftFibrations (nerveMap (SingleObj.mapHom G H f)) :=
  (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_nerveMap_singleObj_mapHom f hf)

private theorem singleObj_composableArrows_ext {G : Type u} [Group G] {n : ℕ}
    {σ τ : ComposableArrows (SingleObj G) n}
    (h : ∀ {i j : Fin (n + 1)} (hij : i ⟶ j), σ.map hij = τ.map hij) : σ = τ := by
  apply CategoryTheory.Functor.ext
  · intro i j hij
    simp only [eqToHom_refl, SingleObj.id_as_one, SingleObj.comp_as_mul, mul_one, one_mul]
    exact h hij
  · intro i
    rfl

/-- A group isomorphism induces an isomorphism of classifying nerves. -/
def nerveSingleObjIsoOfMulEquiv {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    nerve (SingleObj G) ≅ nerve (SingleObj H) where
  hom := nerveMap (SingleObj.mapHom G H e.toMonoidHom)
  inv := nerveMap (SingleObj.mapHom H G e.symm.toMonoidHom)
  hom_inv_id := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro σ
    apply singleObj_composableArrows_ext
    intro i j hij
    exact e.symm_apply_apply (σ.map hij)
  inv_hom_id := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro σ
    apply singleObj_composableArrows_ext
    intro i j hij
    exact e.apply_symm_apply (σ.map hij)

private theorem stdSimplexZero_eq {k : SimplexCategoryᵒᵖ} (x y : (Δ[0] : SSet.{u}).obj k) :
    x = y := by
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact Subsingleton.elim (α := Fin 1) _ _

private theorem singleObj_nerve_map_of_stdSimplexZero {H : Type u} [Group H]
    (v : (Δ[0] : SSet.{u}) ⟶ nerve (SingleObj H)) (k : SimplexCategoryᵒᵖ)
    (t : (Δ[0] : SSet.{u}).obj k) {i j : Fin (k.unop.len + 1)} (hij : i ⟶ j) :
    (v.app k t).map hij = (1 : H) := by
  let c : k.unop ⟶ ⦋0⦌ := SimplexCategory.const k.unop ⦋0⦌ 0
  let t₀ : (Δ[0] : SSet.{u}).obj (op ⦋0⦌) := stdSimplex.obj₀Equiv.symm 0
  have ht : (Δ[0] : SSet.{u}).map c.op t₀ = t := stdSimplexZero_eq _ _
  have hnat := ConcreteCategory.congr_hom (v.naturality c.op) t₀
  change (v.app k ((Δ[0] : SSet.{u}).map c.op t₀)) =
    (nerve (SingleObj H)).map c.op (v.app (op ⦋0⦌) t₀) at hnat
  rw [ht] at hnat
  rw [hnat]
  change (v.app (op ⦋0⦌) t₀).map (c.toOrderHom.monotone.functor.map hij) = (1 : H)
  have hid : c.toOrderHom.monotone.functor.map hij = 𝟙 (0 : Fin 1) := Subsingleton.elim _ _
  rw [hid]
  exact (v.app (op ⦋0⦌) t₀).map_id (0 : Fin 1)

/-- The kernel classifying nerve sits in a literal pullback square over every
vertex of `nerve (SingleObj H)`. -/
theorem isPullback_nerveSingleObj_ker {G H : Type u} [Group G] [Group H]
    (f : G →* H) (v : (Δ[0] : SSet.{u}) ⟶ nerve (SingleObj H)) :
    IsPullback (stdSimplex.isTerminalObj₀.from (nerve (SingleObj f.ker)))
      (nerveMap (SingleObj.mapHom f.ker G f.ker.subtype))
      v (nerveMap (SingleObj.mapHom G H f)) := by
  have hw : stdSimplex.isTerminalObj₀.from (nerve (SingleObj f.ker)) ≫ v =
      nerveMap (SingleObj.mapHom f.ker G f.ker.subtype) ≫
        nerveMap (SingleObj.mapHom G H f) := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro σ
    apply singleObj_composableArrows_ext
    intro i j hij
    change (v.app k _).map hij = f ((σ.map hij).val)
    rw [singleObj_nerve_map_of_stdSimplexZero v k _ hij, (σ.map hij).property]
  apply IsPullback.of_isLimit' ⟨hw⟩
  apply PullbackCone.isLimitAux'
  intro c
  have hmem : ∀ (k : SimplexCategoryᵒᵖ) (x : c.pt.obj k) {i j : Fin (k.unop.len + 1)}
      (hij : i ⟶ j), (c.snd.app k x).map hij ∈ f.ker := by
    intro k x i j hij
    change f ((c.snd.app k x).map hij) = 1
    have hc := ConcreteCategory.congr_hom (NatTrans.congr_app c.condition k) x
    change v.app k (c.fst.app k x) =
      (nerveMap (SingleObj.mapHom G H f)).app k (c.snd.app k x) at hc
    have hmap := congrArg (fun τ : ComposableArrows (SingleObj H) k.unop.len => τ.map hij) hc
    exact hmap.symm.trans (singleObj_nerve_map_of_stdSimplexZero v k (c.fst.app k x) hij)
  let l : c.pt ⟶ nerve (SingleObj f.ker) :=
    { app := fun k => ↾fun x =>
        { obj := fun _ => SingleObj.star f.ker
          map := fun {i j} hij => ⟨(c.snd.app k x).map hij, hmem k x hij⟩
          map_id := fun i => Subtype.ext ((c.snd.app k x).map_id i)
          map_comp := fun {i j l} a b => Subtype.ext ((c.snd.app k x).map_comp a b) }
      naturality := fun {k k'} φ => by
        apply ConcreteCategory.hom_ext
        intro x
        apply singleObj_composableArrows_ext
        intro i j hij
        apply Subtype.ext
        have hn := ConcreteCategory.congr_hom (c.snd.naturality φ) x
        exact congrArg (fun τ : ComposableArrows (SingleObj G) k'.unop.len => τ.map hij) hn }
  refine ⟨l, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_, ?_⟩
  · apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro x
    apply singleObj_composableArrows_ext
    intro i j hij
    rfl
  · intro m _ hm₂
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro x
    apply singleObj_composableArrows_ext
    intro i j hij
    apply Subtype.ext
    have hmx := ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ k) x
    exact congrArg (fun τ : ComposableArrows (SingleObj G) k.unop.len => τ.map hij) hmx

/-- The literal strict vertex fiber of `nerveMap (SingleObj.mapHom G H f)` over
any vertex `v : Δ[0] ⟶ nerve (SingleObj H)` is isomorphic to the classifying
nerve `nerve (SingleObj f.ker)`. -/
def nerveSingleObjVertexFiberIso {G H : Type u} [Group G] [Group H]
    (f : G →* H) (v : (Δ[0] : SSet.{u}) ⟶ nerve (SingleObj H)) :
    pullback v (nerveMap (SingleObj.mapHom G H f)) ≅ nerve (SingleObj f.ker) :=
  ((isPullback_nerveSingleObj_ker f v).isoPullback).symm

end GroupHomNerve

section CyclicPrimePower

/-- The classifying nerve of the standard cyclic group of order `p ^ d`. -/
abbrev cyclicClassifyingNerve (p d : ℕ) : SSet.{0} :=
  nerve (SingleObj (Multiplicative (ZMod (p ^ d))))

/-- The standard surjective cyclic prime-power reduction
`Multiplicative (ZMod (p ^ (r + 1))) →* Multiplicative (ZMod (p ^ r))`. -/
@[expose]
def cyclicReductionHom (p r : ℕ) :
    Multiplicative (ZMod (p ^ (r + 1))) →* Multiplicative (ZMod (p ^ r)) :=
  (ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r))).toAddMonoidHom.toMultiplicative

/-- Formula for `cyclicReductionHom` on elements. -/
@[simp]
theorem cyclicReductionHom_apply (p r : ℕ) (x : Multiplicative (ZMod (p ^ (r + 1)))) :
    cyclicReductionHom p r x =
      Multiplicative.ofAdd
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r)) (Multiplicative.toAdd x)) :=
  rfl

/-- The standard cyclic prime-power reduction is surjective. -/
theorem cyclicReductionHom_surjective (p r : ℕ) :
    Function.Surjective (cyclicReductionHom p r) := by
  intro y
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_succ r)) (Multiplicative.toAdd y)
  exact ⟨Multiplicative.ofAdd x, by
    change Multiplicative.ofAdd (ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r)) x) = y
    rw [hx]
    rfl⟩

/-- The nerve map of the standard surjective cyclic prime-power reduction. -/
def cyclicReductionMap (p r : ℕ) :
    cyclicClassifyingNerve p (r + 1) ⟶ cyclicClassifyingNerve p r :=
  nerveMap (SingleObj.mapHom _ _ (cyclicReductionHom p r))

/-- The nerve of the standard cyclic prime-power reduction is a left fibration. -/
theorem isLeftFibration_cyclicReductionMap (p r : ℕ) :
    IsLeftFibration (cyclicReductionMap p r) :=
  isLeftFibration_nerveMap_singleObj_mapHom (cyclicReductionHom p r)
    (cyclicReductionHom_surjective p r)

private def cyclicKernelAddHom (p r : ℕ) :
    ZMod p →+ ZMod (p ^ (r + 1)) :=
  ZMod.lift p ⟨(AddMonoidHom.mulRight ((p ^ r : ℕ) : ZMod (p ^ (r + 1)))).comp
      (Int.castAddHom (ZMod (p ^ (r + 1)))), by
    change ((p : ℤ) : ZMod (p ^ (r + 1))) * ((p ^ r : ℕ) : ZMod (p ^ (r + 1))) = 0
    rw [Int.cast_natCast, ← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]⟩

private theorem cyclicKernelAddHom_natCast (p r n : ℕ) :
    cyclicKernelAddHom p r (n : ZMod p) = ((n * p ^ r : ℕ) : ZMod (p ^ (r + 1))) := by
  have h : (n : ZMod p) = ((n : ℤ) : ZMod p) := by simp
  rw [h, cyclicKernelAddHom, ZMod.lift_coe]
  change ((n : ℤ) : ZMod (p ^ (r + 1))) * ((p ^ r : ℕ) : ZMod (p ^ (r + 1))) = _
  rw [Int.cast_natCast, ← Nat.cast_mul]

private theorem cyclicKernelAddHom_mem_ker (p : ℕ) [hp : Fact p.Prime] (r : ℕ) (x : ZMod p) :
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r)) (cyclicKernelAddHom p r x) = 0 := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, cyclicKernelAddHom_natCast, map_natCast, Nat.cast_mul,
    ZMod.natCast_self, mul_zero]

private theorem cyclicKernelAddHom_injective (p : ℕ) [hp : Fact p.Prime] (r : ℕ) :
    Function.Injective (cyclicKernelAddHom p r) := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  let : NeZero (p ^ (r + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [← ZMod.natCast_zmod_val x, cyclicKernelAddHom_natCast, ZMod.natCast_eq_zero_iff] at hx
  rw [pow_succ'] at hx
  have hdvd : p ∣ x.val := (Nat.mul_dvd_mul_iff_right (pow_pos hp.out.pos r)).1 hx
  have hlt : x.val < p := ZMod.val_lt x
  have hval : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  rw [← ZMod.natCast_zmod_val x, hval, Nat.cast_zero]

private theorem cyclicKernelAddHom_surjective_ker (p : ℕ) [hp : Fact p.Prime] (r : ℕ)
    (a : ZMod (p ^ (r + 1)))
    (ha : ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r)) a = 0) :
    ∃ x : ZMod p, cyclicKernelAddHom p r x = a := by
  let : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let : NeZero (p ^ (r + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff] at ha
  obtain ⟨q, hq⟩ := ha
  refine ⟨(q : ZMod p), ?_⟩
  rw [cyclicKernelAddHom_natCast, mul_comm, ← hq, ZMod.natCast_zmod_val]

/-- The kernel of the standard cyclic prime-power reduction
`Multiplicative (ZMod (p ^ (r + 1))) →* Multiplicative (ZMod (p ^ r))`
is isomorphic to the cyclic group `Multiplicative (ZMod p)` of order `p`. -/
def cyclicReductionKernelMulEquiv (p : ℕ) [Fact p.Prime] (r : ℕ) :
    Multiplicative (ZMod p) ≃* (cyclicReductionHom p r).ker := by
  let φ : Multiplicative (ZMod p) →* (cyclicReductionHom p r).ker :=
    { toFun := fun x => ⟨(cyclicKernelAddHom p r).toMultiplicative x, by
        change cyclicReductionHom p r ((cyclicKernelAddHom p r).toMultiplicative x) = 1
        change Multiplicative.ofAdd (ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r))
          (cyclicKernelAddHom p r (Multiplicative.toAdd x))) = Multiplicative.ofAdd 0
        rw [cyclicKernelAddHom_mem_ker]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y) }
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro x y hxy
    have h := congrArg (fun z : (cyclicReductionHom p r).ker => Multiplicative.toAdd z.val) hxy
    exact Multiplicative.toAdd.injective (cyclicKernelAddHom_injective p r h)
  · rintro ⟨a, ha⟩
    have ha' : ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r))
        (Multiplicative.toAdd a) = 0 := by
      exact Multiplicative.ofAdd.injective ha
    obtain ⟨x, hx⟩ := cyclicKernelAddHom_surjective_ker p r (Multiplicative.toAdd a) ha'
    refine ⟨Multiplicative.ofAdd x, Subtype.ext ?_⟩
    exact Multiplicative.toAdd.injective hx

/-- The literal strict vertex fiber of the standard cyclic prime-power
reduction nerve map is isomorphic to the classifying nerve of the cyclic group
of order `p`. -/
def cyclicReductionVertexFiberIso (p : ℕ) [Fact p.Prime] (r : ℕ)
    (v : (Δ[0] : SSet.{0}) ⟶ cyclicClassifyingNerve p r) :
    pullback v (cyclicReductionMap p r) ≅ nerve (SingleObj (Multiplicative (ZMod p))) :=
  nerveSingleObjVertexFiberIso (cyclicReductionHom p r) v ≪≫
    (nerveSingleObjIsoOfMulEquiv (cyclicReductionKernelMulEquiv p r)).symm

/-- Identification of `cyclicClassifyingNerve p 1` with the classifying nerve of
`Multiplicative (ZMod p)`. -/
def cyclicClassifyingNerveOneIso (p : ℕ) :
    cyclicClassifyingNerve p 1 ≅ nerve (SingleObj (Multiplicative (ZMod p))) :=
  nerveSingleObjIsoOfMulEquiv
    ((ZMod.ringEquivCongr (pow_one p)).toAddEquiv.toMultiplicative)

/-- Identification of `cyclicClassifyingNerve p 0` with the terminal point `Δ[0]`. -/
def cyclicClassifyingNerveZeroIso (p : ℕ) :
    cyclicClassifyingNerve p 0 ≅ (Δ[0] : SSet.{0}) := by
  haveI : Subsingleton (ZMod (p ^ 0)) := by
    rw [pow_zero]
    infer_instance
  have huniq : ∀ (k : SimplexCategoryᵒᵖ), Subsingleton ((cyclicClassifyingNerve p 0).obj k) := by
    intro k
    refine ⟨fun σ τ => singleObj_composableArrows_ext (fun _ => ?_)⟩
    exact Multiplicative.toAdd.injective (Subsingleton.elim _ _)
  let f : cyclicClassifyingNerve p 0 ⟶ (Δ[0] : SSet.{0}) :=
    stdSimplex.isTerminalObj₀.from _
  haveI : IsIso f := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro k
    rw [isIso_iff_bijective]
    refine ⟨fun x y _ => Subsingleton.elim x y, fun y => ?_⟩
    let σ : (cyclicClassifyingNerve p 0).obj k :=
      { obj := fun _ => SingleObj.star _
        map := fun _ => (1 : Multiplicative (ZMod (p ^ 0)))
        map_id := fun _ => rfl
        map_comp := fun _ _ => by
          rw [SingleObj.comp_as_mul]
          exact (mul_one (1 : Multiplicative (ZMod (p ^ 0)))).symm }
    exact ⟨σ, stdSimplexZero_eq _ _⟩
  exact asIso f

private theorem constantDiagramMap_comp_pre {A B X : SSet.{u}} (q : A ⟶ B) :
    constantDiagramMap B X ≫ (pre q).app X = constantDiagramMap A X := by
  apply uncurry_injective
  rw [uncurry_pre_app, constantDiagramMap, constantDiagramMap, uncurry_curry, uncurry_curry,
    whiskerRight_snd]

/-- A model `K` of the kernel of a group surjection suffices to test the
fiber diagonal. The resulting map `Map(BH, X) → Map(BG, X)` has a simplicial
homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_pre_of_surjective_of_kerEquiv
    {G H K : Type u} [Group G] [Group H] [Group K]
    (f : G →* H) (hf : Function.Surjective f) (i : K ≃* f.ker)
    {X : SSet.{u}} [X.KanComplex]
    (hK : simplicialGeometricWeakEquivalences (constantDiagramMap (nerve (SingleObj K)) X)) :
    HasSimplicialHomotopyInverse ((pre (nerveMap (SingleObj.mapHom G H f))).app X) := by
  apply hasSimplicialHomotopyInverse_pre_of_leftFibrations_of_fiberDiagonal _
    (leftFibrations_nerveMap_singleObj_mapHom f hf)
  intro v
  let e := nerveSingleObjVertexFiberIso f v ≪≫ (nerveSingleObjIsoOfMulEquiv i).symm
  have hnat : constantDiagramMap (nerve (SingleObj K)) X ≫ (pre e.hom).app X =
      curry (snd (pullback v (nerveMap (SingleObj.mapHom G H f))) X) :=
    constantDiagramMap_comp_pre e.hom
  have : IsIso ((pre e.hom).app X) := by
    change IsIso ((MonoidalClosed.internalHom.map e.hom.op).app X)
    infer_instance
  rw [← hnat]
  exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
    ((pre e.hom).app X)).2 hK

/-- Precomposition by the classifying map of a group surjection is a weak
equivalence if the constant diagonal for its kernel is a weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_pre_of_surjective_of_kerDiagonal
    {G H : Type u} [Group G] [Group H] (f : G →* H) (hf : Function.Surjective f)
    {X : SSet.{u}} [X.KanComplex]
    (hK : simplicialGeometricWeakEquivalences (constantDiagramMap (nerve (SingleObj f.ker)) X)) :
    simplicialGeometricWeakEquivalences ((pre (nerveMap (SingleObj.mapHom G H f))).app X) :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_pre_of_surjective_of_kerEquiv f hf (MulEquiv.refl _) hK)

/-- Under the prime-order constant diagonal weak equivalence hypothesis for a
Kan complex `X`, every standard cyclic prime-power reduction induces a
geometric weak equivalence on internal mapping spaces into `X`. -/
theorem simplicialGeometricWeakEquivalences_pre_cyclicReductionMap
    (p : ℕ) [Fact p.Prime] (X : SSet.{0}) [X.KanComplex]
    (h1 : simplicialGeometricWeakEquivalences
      (constantDiagramMap (nerve (SingleObj (Multiplicative (ZMod p)))) X))
    (r : ℕ) :
    simplicialGeometricWeakEquivalences ((pre (cyclicReductionMap p r)).app X) := by
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_pre_of_surjective_of_kerEquiv (cyclicReductionHom p r)
      (cyclicReductionHom_surjective p r) (cyclicReductionKernelMulEquiv p r) h1)

/-- Conditional cyclic prime-power induction: for a prime `p` and a Kan complex
`X`, if the constant diagonal `X ⟶ Map(B(Z/pZ), X)` is a geometric weak
equivalence, then so is `X ⟶ Map(B(Z/p^d Z), X)` for every `d : ℕ`. -/
theorem simplicialGeometricWeakEquivalences_constantDiagramMap_cyclicPrimePower
    (p : ℕ) [Fact p.Prime] (X : SSet.{0}) [X.KanComplex]
    (h1 : simplicialGeometricWeakEquivalences
      (constantDiagramMap (nerve (SingleObj (Multiplicative (ZMod p)))) X))
    (d : ℕ) :
    simplicialGeometricWeakEquivalences (constantDiagramMap (cyclicClassifyingNerve p d) X) := by
  induction d with
  | zero =>
    let e := cyclicClassifyingNerveZeroIso p
    have h0 : constantDiagramMap (Δ[0] : SSet.{0}) X ≫ (pre e.hom).app X =
        constantDiagramMap (cyclicClassifyingNerve p 0) X :=
      constantDiagramMap_comp_pre e.hom
    rw [← h0]
    have : IsIso (constantDiagramMap (Δ[0] : SSet.{0}) X) := by
      have heq : constantDiagramMap (Δ[0] : SSet.{0}) X = pointCotensorNatIso.inv.app X := by
        rw [← cancel_mono (pointCotensorNatIso.hom.app X), Iso.inv_hom_id_app]
        rw [pointCotensorNatIso_hom_app, ← Category.assoc]
        have hnat : constantDiagramMap (Δ[0] : SSet.{0}) X ≫
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) =
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
              (Δ[0] : SSet.{0}) ◁ constantDiagramMap (Δ[0] : SSet.{0}) X := by
          apply CartesianMonoidalCategory.hom_ext
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp
        rw [hnat, Category.assoc]
        change lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
          uncurry (curry (snd (Δ[0] : SSet.{0}) X)) = 𝟙 X
        rw [uncurry_curry, lift_snd]
      rw [heq]
      infer_instance
    have : IsIso ((pre e.hom).app X) := by
      refine ⟨(pre e.inv).app X, ?_, ?_⟩
      · rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl
      · rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl
    exact simplicialGeometricWeakEquivalences.of_isIso _
  | succ r ih =>
    have : simplicialGeometricWeakEquivalences.{0}.IsMultiplicative := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      infer_instance
    rw [← constantDiagramMap_comp_pre (cyclicReductionMap p r)]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ ih
      (simplicialGeometricWeakEquivalences_pre_cyclicReductionMap p X h1 r)

/-- Same conditional cyclic prime-power induction stated directly with the
`d = 1` classifying nerve `cyclicClassifyingNerve p 1` as hypothesis. -/
theorem simplicialGeometricWeakEquivalences_constantDiagramMap_cyclicPrimePower_of_one
    (p : ℕ) [Fact p.Prime] (X : SSet.{0}) [X.KanComplex]
    (h1 : simplicialGeometricWeakEquivalences (constantDiagramMap (cyclicClassifyingNerve p 1) X))
    (d : ℕ) :
    simplicialGeometricWeakEquivalences (constantDiagramMap (cyclicClassifyingNerve p d) X) := by
  apply simplicialGeometricWeakEquivalences_constantDiagramMap_cyclicPrimePower p X _ d
  let e := cyclicClassifyingNerveOneIso p
  have hnat : constantDiagramMap (nerve (SingleObj (Multiplicative (ZMod p)))) X ≫
      (pre e.hom).app X = constantDiagramMap (cyclicClassifyingNerve p 1) X :=
    constantDiagramMap_comp_pre e.hom
  have : IsIso ((pre e.hom).app X) := by
    refine ⟨(pre e.inv).app X, ?_, ?_⟩
    · rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl
    · rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl
  exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ ((pre e.hom).app X)).1
    (hnat.symm ▸ h1)

end CyclicPrimePower

end

end HigherToposTheory.WielandProfiniteSite
