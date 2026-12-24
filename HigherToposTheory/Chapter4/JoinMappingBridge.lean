module

public import HigherToposTheory.Chapter4.NaturalJoinMappingComparison
import all HigherToposTheory.Chapter4.NaturalJoinMappingComparison
public import HigherToposTheory.Chapter2.JoinedAnodyneExtensions
public import HigherToposTheory.Chapter2.RightMappingGeometricCounit
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter3.CovariantMappingSimplexComparisons
public import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter1.SimplicialJoinDegreewise
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.CoherentNerveRightMapping
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinUnit
import LeanFormalizations.Quasicategories.SubdivisionLastVertexEquivalence
import LeanFormalizations.Quasicategories.SimplicialLeftAdjointMonomorphisms
import LeanFormalizations.Quasicategories.MappingSpaceDuality

/-!
# Functorial four-arrow weak-equivalence chain for join mapping spaces

This module formalizes [HTT Remark 4.1.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=243)
(April 9, 2017, printed p. 225, PDF p. 243) together with the two-object ∞-category construction
from the proof of Lemma 4.1.1.5 (printed pp. 224–225).
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom realizedHomMap)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

private theorem fin_two_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private theorem rev_map_rev_map {m n : SimplexCategory} (f : m ⟶ n) :
    SimplexCategory.rev.map (SimplexCategory.rev.map f) = f := by
  ext i
  change (((f.toOrderHom i.rev.rev).rev).rev : ℕ) = (f.toOrderHom i : ℕ)
  rw [Fin.rev_rev, Fin.rev_rev]

/-- The simplicial opposite of the Book join is the join of the opposites in reversed order. -/
@[expose]
def joinOpIso (X Y : SSet.{u}) :
    (simplicialJoin X Y).op ≅ simplicialJoin Y.op X.op :=
  simplicialJoinOpIso X Y

private theorem joinOpIso_inl (X Y : SSet.{u}) :
    SSet.opFunctor.map (simplicialJoinInl X Y) ≫ (joinOpIso X Y).hom =
      simplicialJoinInr Y.op X.op :=
  simplicialJoinOpIso_inl X Y

private theorem joinOpIso_inr (X Y : SSet.{u}) :
    SSet.opFunctor.map (simplicialJoinInr X Y) ≫ (joinOpIso X Y).hom =
      simplicialJoinInl Y.op X.op :=
  simplicialJoinOpIso_inr X Y

private theorem joinOpIso_naturality {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    SSet.opFunctor.map (simplicialJoinBifunctor.map (f ×ₘ g)) ≫ (joinOpIso X' Y').hom =
      (joinOpIso X Y).hom ≫
        simplicialJoinBifunctor.map (SSet.opFunctor.map g ×ₘ SSet.opFunctor.map f) :=
  simplicialJoinOpIso_naturality f g

/-! ### Cut fibers and the two-object simplicial set `D` of HTT Lemma 4.1.1.5 -/

section CutFibers

/-- The strict left endpoint fiber `s⁻¹(0) ⊆ Δ[n]` of a cut `s : ⦋n⦌ ⟶ ⦋1⦌`. -/
@[expose]
def cutLeftFiber {n : SimplexCategory} (cut : n ⟶ ⦋1⦌) :
    (SSet.stdSimplex.{u}.obj n).Subcomplex where
  obj _ := {α | ∀ i, ((SSet.stdSimplex.objEquiv α) ≫ cut).toOrderHom i = 0}
  map f _ hα i := hα (f.unop.toOrderHom i)

/-- The strict right endpoint fiber `s⁻¹(1) ⊆ Δ[n]` of a cut `s : ⦋n⦌ ⟶ ⦋1⦌`. -/
@[expose]
def cutRightFiber {n : SimplexCategory} (cut : n ⟶ ⦋1⦌) :
    (SSet.stdSimplex.{u}.obj n).Subcomplex where
  obj _ := {α | ∀ i, ((SSet.stdSimplex.objEquiv α) ≫ cut).toOrderHom i = 1}
  map f _ hα i := hα (f.unop.toOrderHom i)

private theorem stdSimplex_objEquiv_map {m n : SimplexCategory} (f : m ⟶ n)
    (k : SimplexCategoryᵒᵖ) (α : (SSet.stdSimplex.{u}.obj m).obj k) :
    SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map f).app k α) =
      SSet.stdSimplex.objEquiv α ≫ f :=
  rfl

/-- Functoriality of the left cut fiber along a simplex operator. -/
@[expose]
def cutLeftFiberMap {m n : SimplexCategory} (f : m ⟶ n) (cut : n ⟶ ⦋1⦌) :
    (cutLeftFiber.{u} (f ≫ cut) : SSet.{u}) ⟶ (cutLeftFiber.{u} cut : SSet.{u}) where
  app k := ↾fun ⟨α, hα⟩ ↦
    ⟨(SSet.stdSimplex.map f).app k α, fun i ↦ by
      rw [stdSimplex_objEquiv_map, Category.assoc]
      exact hα i⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro ⟨α, _⟩
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((SSet.stdSimplex.map f).naturality _) α

/-- Functoriality of the right cut fiber along a simplex operator. -/
@[expose]
def cutRightFiberMap {m n : SimplexCategory} (f : m ⟶ n) (cut : n ⟶ ⦋1⦌) :
    (cutRightFiber.{u} (f ≫ cut) : SSet.{u}) ⟶ (cutRightFiber.{u} cut : SSet.{u}) where
  app k := ↾fun ⟨α, hα⟩ ↦
    ⟨(SSet.stdSimplex.map f).app k α, fun i ↦ by
      rw [stdSimplex_objEquiv_map, Category.assoc]
      exact hα i⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro ⟨α, _⟩
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((SSet.stdSimplex.map f).naturality _) α

private theorem cutLeftFiber_eqToHom_val {n : SimplexCategory} {c₁ c₂ : n ⟶ ⦋1⦌}
    (h : c₁ = c₂) (k : SimplexCategoryᵒᵖ) (x : (cutLeftFiber.{u} c₁ : SSet.{u}).obj k) :
    ((eqToHom (congrArg (fun c ↦ (cutLeftFiber.{u} c : SSet.{u})) h)).app k x).1 = x.1 := by
  subst h; rfl

private theorem cutRightFiber_eqToHom_val {n : SimplexCategory} {c₁ c₂ : n ⟶ ⦋1⦌}
    (h : c₁ = c₂) (k : SimplexCategoryᵒᵖ) (x : (cutRightFiber.{u} c₁ : SSet.{u}).obj k) :
    ((eqToHom (congrArg (fun c ↦ (cutRightFiber.{u} c : SSet.{u})) h)).app k x).1 = x.1 := by
  subst h; rfl

@[simp]
theorem cutLeftFiberMap_id {n : SimplexCategory} (cut : n ⟶ ⦋1⦌) :
    cutLeftFiberMap.{u} (𝟙 n) cut =
      eqToHom (congrArg (fun c ↦ (cutLeftFiber.{u} c : SSet.{u})) (Category.id_comp cut)) := by
  ext k x
  apply Subtype.ext
  have hr := cutLeftFiber_eqToHom_val (Category.id_comp cut) k x
  have hl : ((cutLeftFiberMap.{u} (𝟙 n) cut).app k x).1 = x.1 := by
    change (SSet.stdSimplex.map (𝟙 n)).app k x.1 = x.1
    rw [CategoryTheory.Functor.map_id]
    rfl
  exact hl.trans hr.symm

@[simp]
theorem cutRightFiberMap_id {n : SimplexCategory} (cut : n ⟶ ⦋1⦌) :
    cutRightFiberMap.{u} (𝟙 n) cut =
      eqToHom (congrArg (fun c ↦ (cutRightFiber.{u} c : SSet.{u})) (Category.id_comp cut)) := by
  ext k x
  apply Subtype.ext
  have hr := cutRightFiber_eqToHom_val (Category.id_comp cut) k x
  have hl : ((cutRightFiberMap.{u} (𝟙 n) cut).app k x).1 = x.1 := by
    change (SSet.stdSimplex.map (𝟙 n)).app k x.1 = x.1
    rw [CategoryTheory.Functor.map_id]
    rfl
  exact hl.trans hr.symm

theorem cutLeftFiberMap_comp {k m n : SimplexCategory} (g : k ⟶ m) (f : m ⟶ n) (cut : n ⟶ ⦋1⦌) :
    cutLeftFiberMap.{u} (g ≫ f) cut =
      eqToHom (congrArg (fun c ↦ (cutLeftFiber.{u} c : SSet.{u})) (Category.assoc g f cut)) ≫
        cutLeftFiberMap.{u} g (f ≫ cut) ≫ cutLeftFiberMap.{u} f cut := by
  ext d x
  apply Subtype.ext
  have hr := cutLeftFiber_eqToHom_val (Category.assoc g f cut) d x
  change (SSet.stdSimplex.map (g ≫ f)).app d x.1 =
    (SSet.stdSimplex.map f).app d ((SSet.stdSimplex.map g).app d
      ((eqToHom (congrArg (fun c ↦ (cutLeftFiber.{u} c : SSet.{u})) (Category.assoc g f cut))).app d x).1)
  rw [hr, CategoryTheory.Functor.map_comp]
  rfl

theorem cutRightFiberMap_comp {k m n : SimplexCategory} (g : k ⟶ m) (f : m ⟶ n) (cut : n ⟶ ⦋1⦌) :
    cutRightFiberMap.{u} (g ≫ f) cut =
      eqToHom (congrArg (fun c ↦ (cutRightFiber.{u} c : SSet.{u})) (Category.assoc g f cut)) ≫
        cutRightFiberMap.{u} g (f ≫ cut) ≫ cutRightFiberMap.{u} f cut := by
  ext d x
  apply Subtype.ext
  have hr := cutRightFiber_eqToHom_val (Category.assoc g f cut) d x
  change (SSet.stdSimplex.map (g ≫ f)).app d x.1 =
    (SSet.stdSimplex.map f).app d ((SSet.stdSimplex.map g).app d
      ((eqToHom (congrArg (fun c ↦ (cutRightFiber.{u} c : SSet.{u})) (Category.assoc g f cut))).app d x).1)
  rw [hr, CategoryTheory.Functor.map_comp]
  rfl

/-- The join domain `(K ⊗ s⁻¹(0)) ⋆ (L ⊗ s⁻¹(1))` attached to a cut `s : ⦋n⦌ ⟶ ⦋1⦌`. -/
abbrev cutJoinDomain (K L : SSet.{u}) {n : SimplexCategory} (cut : n ⟶ ⦋1⦌) : SSet.{u} :=
  simplicialJoin (K ⊗ (cutLeftFiber.{u} cut : SSet.{u})) (L ⊗ (cutRightFiber.{u} cut : SSet.{u}))

/-- Restriction of the cut join domain along a simplex operator `f : m ⟶ n`. -/
@[expose]
def cutJoinDomainMap (K L : SSet.{u}) {m n : SimplexCategory} (f : m ⟶ n) (cut : n ⟶ ⦋1⦌) :
    cutJoinDomain K L (f ≫ cut) ⟶ cutJoinDomain K L cut :=
  simplicialJoinBifunctor.map ((K ◁ cutLeftFiberMap.{u} f cut) ×ₘ (L ◁ cutRightFiberMap.{u} f cut))

private theorem eqToHom_cutJoinDomain (K L : SSet.{u}) {n : SimplexCategory} {c₁ c₂ : n ⟶ ⦋1⦌}
    (h : c₁ = c₂) :
    simplicialJoinBifunctor.map
      ((K ◁ eqToHom (congrArg (fun c ↦ (cutLeftFiber.{u} c : SSet.{u})) h)) ×ₘ
       (L ◁ eqToHom (congrArg (fun c ↦ (cutRightFiber.{u} c : SSet.{u})) h))) =
      eqToHom (congrArg (cutJoinDomain K L) h) := by
  subst h
  change simplicialJoinBifunctor.map ((K ◁ 𝟙 _) ×ₘ (L ◁ 𝟙 _)) = 𝟙 _
  rw [whiskerLeft_id, whiskerLeft_id]
  exact simplicialJoinBifunctor.map_id _

theorem cutJoinDomainMap_id (K L : SSet.{u}) {n : SimplexCategory} (cut : n ⟶ ⦋1⦌) :
    cutJoinDomainMap K L (𝟙 n) cut =
      eqToHom (congrArg (cutJoinDomain K L) (Category.id_comp cut)) := by
  rw [cutJoinDomainMap, cutLeftFiberMap_id, cutRightFiberMap_id,
    eqToHom_cutJoinDomain K L (Category.id_comp cut)]

theorem cutJoinDomainMap_comp (K L : SSet.{u}) {k m n : SimplexCategory}
    (g : k ⟶ m) (f : m ⟶ n) (cut : n ⟶ ⦋1⦌) :
    cutJoinDomainMap K L (g ≫ f) cut =
      eqToHom (congrArg (cutJoinDomain K L) (Category.assoc g f cut)) ≫
        cutJoinDomainMap K L g (f ≫ cut) ≫ cutJoinDomainMap K L f cut := by
  rw [cutJoinDomainMap, cutLeftFiberMap_comp, cutRightFiberMap_comp,
    ← eqToHom_cutJoinDomain K L (Category.assoc g f cut)]
  simp only [cutJoinDomainMap, ← Functor.map_comp]
  congr 1

end CutFibers

section BridgeObject

variable {K L C K' L' C' : SSet.{u}} (p : K ⟶ C) (q : L ⟶ C)

/-- An `n`-simplex of the two-object simplicial set `D` from HTT Lemma 4.1.1.5, stored in
universe `u` via the internal hom vertex equivalence `(A ⟶ C) ≃ ((ihom A).obj C) _⦋0⦌`. -/
structure JoinMappingBridgeSimplex (p : K ⟶ C) (q : L ⟶ C) (n : SimplexCategory) : Type u where
  cut : n ⟶ ⦋1⦌
  extVertex : ((ihom (cutJoinDomain K L cut)).obj C) _⦋0⦌
  left_eq : simplicialJoinInl _ _ ≫ (SSet.functionSpaceVertexEquiv _ C).symm extVertex =
    fst K _ ≫ p
  right_eq : simplicialJoinInr _ _ ≫ (SSet.functionSpaceVertexEquiv _ C).symm extVertex =
    fst L _ ≫ q

/-- The actual simplicial map `(K ⊗ s⁻¹(0)) ⋆ (L ⊗ s⁻¹(1)) ⟶ C` underlying a simplex of `D`. -/
@[expose]
def JoinMappingBridgeSimplex.ext {n : SimplexCategory}
    (x : JoinMappingBridgeSimplex p q n) : cutJoinDomain K L x.cut ⟶ C :=
  (SSet.functionSpaceVertexEquiv _ C).symm x.extVertex

/-- Construct a simplex of `D` directly from a cut and an actual extension map. -/
@[expose]
def JoinMappingBridgeSimplex.mkOfExt {n : SimplexCategory} (cut : n ⟶ ⦋1⦌)
    (e : cutJoinDomain K L cut ⟶ C)
    (hl : simplicialJoinInl _ _ ≫ e = fst K _ ≫ p)
    (hr : simplicialJoinInr _ _ ≫ e = fst L _ ≫ q) :
    JoinMappingBridgeSimplex p q n where
  cut := cut
  extVertex := SSet.functionSpaceVertexEquiv _ C e
  left_eq := by simpa only [Equiv.symm_apply_apply] using hl
  right_eq := by simpa only [Equiv.symm_apply_apply] using hr

@[simp]
theorem JoinMappingBridgeSimplex.mkOfExt_cut {n : SimplexCategory} (cut : n ⟶ ⦋1⦌)
    (e : cutJoinDomain K L cut ⟶ C)
    (hl : simplicialJoinInl _ _ ≫ e = fst K _ ≫ p)
    (hr : simplicialJoinInr _ _ ≫ e = fst L _ ≫ q) :
    (JoinMappingBridgeSimplex.mkOfExt p q cut e hl hr).cut = cut :=
  rfl

@[simp]
theorem JoinMappingBridgeSimplex.mkOfExt_ext {n : SimplexCategory} (cut : n ⟶ ⦋1⦌)
    (e : cutJoinDomain K L cut ⟶ C)
    (hl : simplicialJoinInl _ _ ≫ e = fst K _ ≫ p)
    (hr : simplicialJoinInr _ _ ≫ e = fst L _ ≫ q) :
    (JoinMappingBridgeSimplex.mkOfExt p q cut e hl hr).ext = e :=
  Equiv.symm_apply_apply (SSet.functionSpaceVertexEquiv _ C) e

theorem JoinMappingBridgeSimplex.ext_eq {n : SimplexCategory}
    {x y : JoinMappingBridgeSimplex p q n} (hcut : x.cut = y.cut)
    (hext : x.ext = eqToHom (congrArg (cutJoinDomain K L) hcut) ≫ y.ext) : x = y := by
  rcases x with ⟨cx, vx, hlx, hrx⟩
  rcases y with ⟨cy, vy, hly, hry⟩
  dsimp only at hcut
  subst hcut
  simp only [eqToHom_refl, Category.id_comp, JoinMappingBridgeSimplex.ext] at hext
  have hv : vx = vy := (SSet.functionSpaceVertexEquiv _ C).symm.injective hext
  subst hv
  rfl

theorem JoinMappingBridgeSimplex.ext_eq_of_cut {n : SimplexCategory} {cut : n ⟶ ⦋1⦌}
    {x y : JoinMappingBridgeSimplex p q n} (hx : x.cut = cut) (hy : y.cut = cut)
    {ex ey : cutJoinDomain K L cut ⟶ C}
    (hex : x.ext = eqToHom (congrArg (cutJoinDomain K L) hx) ≫ ex)
    (hey : y.ext = eqToHom (congrArg (cutJoinDomain K L) hy) ≫ ey)
    (h : ex = ey) : x = y := by
  refine JoinMappingBridgeSimplex.ext_eq p q (hx.trans hy.symm) ?_
  rw [hex, hey, ← Category.assoc, eqToHom_trans, h]

/-- Restrict a simplex of `D` along a simplex operator `f : m ⟶ n`. -/
@[expose]
def JoinMappingBridgeSimplex.restrict {m n : SimplexCategory} (f : m ⟶ n)
    (x : JoinMappingBridgeSimplex p q n) : JoinMappingBridgeSimplex p q m :=
  JoinMappingBridgeSimplex.mkOfExt p q (f ≫ x.cut)
    (cutJoinDomainMap K L f x.cut ≫ x.ext)
    (by
      rw [cutJoinDomainMap, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
      have hx : simplicialJoinInl _ _ ≫ x.ext = fst K _ ≫ p := x.left_eq
      rw [hx, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst])
    (by
      rw [cutJoinDomainMap, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
      have hx : simplicialJoinInr _ _ ≫ x.ext = fst L _ ≫ q := x.right_eq
      rw [hx, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst])

@[simp]
theorem JoinMappingBridgeSimplex.restrict_cut {m n : SimplexCategory} (f : m ⟶ n)
    (x : JoinMappingBridgeSimplex p q n) :
    (JoinMappingBridgeSimplex.restrict p q f x).cut = f ≫ x.cut :=
  rfl

@[simp]
theorem JoinMappingBridgeSimplex.restrict_ext {m n : SimplexCategory} (f : m ⟶ n)
    (x : JoinMappingBridgeSimplex p q n) :
    (JoinMappingBridgeSimplex.restrict p q f x).ext = cutJoinDomainMap K L f x.cut ≫ x.ext :=
  JoinMappingBridgeSimplex.mkOfExt_ext p q _ _ _ _

/-- The two-object simplicial set `D` constructed in the proof of HTT Lemma 4.1.1.5
(April 9, 2017, printed p. 225, PDF p. 243). -/
@[expose]
def joinMappingBridge : SSet.{u} where
  obj n := JoinMappingBridgeSimplex p q n.unop
  map {n m} f := ↾JoinMappingBridgeSimplex.restrict p q f.unop
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    apply JoinMappingBridgeSimplex.ext_eq p q (Category.id_comp x.cut)
    change (JoinMappingBridgeSimplex.restrict p q (𝟙 n.unop) x).ext = _
    rw [JoinMappingBridgeSimplex.restrict_ext, cutJoinDomainMap_id]
    rfl
  map_comp {n m k} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply JoinMappingBridgeSimplex.ext_eq p q (Category.assoc g.unop f.unop x.cut)
    change (JoinMappingBridgeSimplex.restrict p q (g.unop ≫ f.unop) x).ext =
      eqToHom (congrArg (cutJoinDomain K L) (Category.assoc g.unop f.unop x.cut)) ≫
        (JoinMappingBridgeSimplex.restrict p q g.unop
          (JoinMappingBridgeSimplex.restrict p q f.unop x)).ext
    rw [JoinMappingBridgeSimplex.restrict_ext, JoinMappingBridgeSimplex.restrict_ext,
      JoinMappingBridgeSimplex.restrict_ext, cutJoinDomainMap_comp]
    exact (Category.assoc _ _ _).trans
      (congrArg (eqToHom (congrArg (cutJoinDomain K L) (Category.assoc g.unop f.unop x.cut)) ≫ ·)
        (Category.assoc _ _ _))

/-- The canonical projection `D ⟶ Δ[1]` remembering the cut of each simplex. -/
@[expose]
def joinMappingBridgeProjection : joinMappingBridge p q ⟶ (Δ[1] : SSet.{u}) where
  app _ := ↾fun x ↦ SSet.stdSimplex.objEquiv.symm x.cut
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.stdSimplex.objEquiv.injective
    rfl

/-- A cut constant at `0` has empty right fiber, so the left join inclusion is an isomorphism. -/
theorem isIso_simplicialJoinInl_of_cut_zero {n : SimplexCategory} (cut : n ⟶ ⦋1⦌)
    (h : ∀ i, cut.toOrderHom i = 0) :
    IsIso (simplicialJoinInl (K ⊗ (cutLeftFiber.{u} cut : SSet.{u}))
      (L ⊗ (cutRightFiber.{u} cut : SSet.{u}))) := by
  have hempty : ∀ m, IsEmpty ((L ⊗ (cutRightFiber.{u} cut : SSet.{u})).obj m) := fun m ↦
    ⟨fun ⟨_, ⟨α, hα⟩⟩ ↦ by
      have h0 := h ((SSet.stdSimplex.objEquiv α).toOrderHom 0)
      have h1 := hα 0
      change cut.toOrderHom ((SSet.stdSimplex.objEquiv α).toOrderHom 0) = 1 at h1
      rw [h0] at h1
      exact absurd h1 (by decide)⟩
  let hInit : IsInitial (L ⊗ (cutRightFiber.{u} cut : SSet.{u})) :=
    IsInitial.ofUniqueHom
      (fun _ ↦ { app m := ↾fun x ↦ (hempty m).elim x
                 naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro x; exact (hempty _).elim x })
      (fun _ _ ↦ by ext m x; exact (hempty m).elim x)
  let e : (⊥_ SSet.{u}) ≅ L ⊗ (cutRightFiber.{u} cut : SSet.{u}) :=
    initialIsInitial.uniqueUpToIso hInit
  have h1 : IsIso (simplicialJoinInl (K ⊗ (cutLeftFiber.{u} cut : SSet.{u})) (⊥_ SSet.{u})) :=
    isIso_simplicialJoinInl_initial (K ⊗ (cutLeftFiber.{u} cut : SSet.{u}))
  have h2 : IsIso (simplicialJoinBifunctor.map
      (𝟙 (K ⊗ (cutLeftFiber.{u} cut : SSet.{u})) ×ₘ e.hom)) :=
    (simplicialJoinBifunctor.mapIso ((Iso.refl _).prod e)).isIso_hom
  have hnat := simplicialJoinInl_naturality (𝟙 (K ⊗ (cutLeftFiber.{u} cut : SSet.{u}))) e.hom
  rw [Category.id_comp] at hnat
  have hcomp : IsIso (simplicialJoinInl (K ⊗ (cutLeftFiber.{u} cut : SSet.{u})) (⊥_ SSet.{u}) ≫
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ e.hom)) := @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
  rwa [hnat] at hcomp

/-- A cut constant at `1` has empty left fiber, so the right join inclusion is an isomorphism. -/
theorem isIso_simplicialJoinInr_of_cut_one {n : SimplexCategory} (cut : n ⟶ ⦋1⦌)
    (h : ∀ i, cut.toOrderHom i = 1) :
    IsIso (simplicialJoinInr (K ⊗ (cutLeftFiber.{u} cut : SSet.{u}))
      (L ⊗ (cutRightFiber.{u} cut : SSet.{u}))) := by
  have hempty : ∀ m, IsEmpty ((K ⊗ (cutLeftFiber.{u} cut : SSet.{u})).obj m) := fun m ↦
    ⟨fun ⟨_, ⟨α, hα⟩⟩ ↦ by
      have h1 := h ((SSet.stdSimplex.objEquiv α).toOrderHom 0)
      have h0 := hα 0
      change cut.toOrderHom ((SSet.stdSimplex.objEquiv α).toOrderHom 0) = 0 at h0
      rw [h1] at h0
      exact absurd h0 (by decide)⟩
  let hInit : IsInitial (K ⊗ (cutLeftFiber.{u} cut : SSet.{u})) :=
    IsInitial.ofUniqueHom
      (fun _ ↦ { app m := ↾fun x ↦ (hempty m).elim x
                 naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro x; exact (hempty _).elim x })
      (fun _ _ ↦ by ext m x; exact (hempty m).elim x)
  let e : (⊥_ SSet.{u}) ≅ K ⊗ (cutLeftFiber.{u} cut : SSet.{u}) :=
    initialIsInitial.uniqueUpToIso hInit
  have h1 : IsIso (simplicialJoinInr (⊥_ SSet.{u}) (L ⊗ (cutRightFiber.{u} cut : SSet.{u}))) :=
    isIso_simplicialJoinInr_initial (L ⊗ (cutRightFiber.{u} cut : SSet.{u}))
  have h2 : IsIso (simplicialJoinBifunctor.map
      (e.hom ×ₘ 𝟙 (L ⊗ (cutRightFiber.{u} cut : SSet.{u})))) :=
    (simplicialJoinBifunctor.mapIso (e.prod (Iso.refl _))).isIso_hom
  have hnat := simplicialJoinInr_naturality e.hom (𝟙 (L ⊗ (cutRightFiber.{u} cut : SSet.{u})))
  rw [Category.id_comp] at hnat
  have hcomp : IsIso (simplicialJoinInr (⊥_ SSet.{u}) (L ⊗ (cutRightFiber.{u} cut : SSet.{u})) ≫
      simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 _)) := @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
  rwa [hnat] at hcomp

/-- The unique simplex of `D` over a cut constant at `0`. -/
@[expose]
def joinMappingBridgeZeroSimplex {n : SimplexCategory} (cut : n ⟶ ⦋1⦌)
    (h : ∀ i, cut.toOrderHom i = 0) : (joinMappingBridge p q).obj (op n) := by
  letI := isIso_simplicialJoinInl_of_cut_zero (K := K) (L := L) cut h
  refine JoinMappingBridgeSimplex.mkOfExt p q cut
    (inv (simplicialJoinInl _ _) ≫ fst K _ ≫ p)
    (by simp) ?_
  ext m ⟨_, ⟨α, hα⟩⟩
  have h0 := h ((SSet.stdSimplex.objEquiv α).toOrderHom 0)
  have h1 := hα 0
  change cut.toOrderHom ((SSet.stdSimplex.objEquiv α).toOrderHom 0) = 1 at h1
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- The unique simplex of `D` over a cut constant at `1`. -/
@[expose]
def joinMappingBridgeOneSimplex {n : SimplexCategory} (cut : n ⟶ ⦋1⦌)
    (h : ∀ i, cut.toOrderHom i = 1) : (joinMappingBridge p q).obj (op n) := by
  letI := isIso_simplicialJoinInr_of_cut_one (K := K) (L := L) cut h
  refine JoinMappingBridgeSimplex.mkOfExt p q cut
    (inv (simplicialJoinInr _ _) ≫ fst L _ ≫ q) ?_ (by simp)
  ext m ⟨_, ⟨α, hα⟩⟩
  have h1 := h ((SSet.stdSimplex.objEquiv α).toOrderHom 0)
  have h0 := hα 0
  change cut.toOrderHom ((SSet.stdSimplex.objEquiv α).toOrderHom 0) = 0 at h0
  rw [h1] at h0
  exact absurd h0 (by decide)

/-- Any two simplices of `D` over the same cut constant at `0` are equal. -/
theorem joinMappingBridge_eq_of_cut_zero {n : SimplexCategory}
    {x y : (joinMappingBridge p q).obj (op n)} (hcut : x.cut = y.cut)
    (h : ∀ i, x.cut.toOrderHom i = 0) : x = y := by
  rcases x with ⟨cx, vx, hlx, hrx⟩
  rcases y with ⟨cy, vy, hly, hry⟩
  dsimp only at hcut h
  subst hcut
  refine JoinMappingBridgeSimplex.ext_eq p q rfl ?_
  have := isIso_simplicialJoinInl_of_cut_zero (K := K) (L := L) cx h
  apply (cancel_epi (simplicialJoinInl _ _)).1
  simpa only [eqToHom_refl, Category.id_comp, JoinMappingBridgeSimplex.ext] using hlx.trans hly.symm

/-- Any two simplices of `D` over the same cut constant at `1` are equal. -/
theorem joinMappingBridge_eq_of_cut_one {n : SimplexCategory}
    {x y : (joinMappingBridge p q).obj (op n)} (hcut : x.cut = y.cut)
    (h : ∀ i, x.cut.toOrderHom i = 1) : x = y := by
  rcases x with ⟨cx, vx, hlx, hrx⟩
  rcases y with ⟨cy, vy, hly, hry⟩
  dsimp only at hcut h
  subst hcut
  refine JoinMappingBridgeSimplex.ext_eq p q rfl ?_
  have := isIso_simplicialJoinInr_of_cut_one (K := K) (L := L) cx h
  apply (cancel_epi (simplicialJoinInr _ _)).1
  simpa only [eqToHom_refl, Category.id_comp, JoinMappingBridgeSimplex.ext] using hrx.trans hry.symm

/-- The left vertex `x` of `D` lying over `0 ∈ Δ[1]`. -/
@[expose]
def joinMappingBridgeLeftVertex : (joinMappingBridge p q) _⦋0⦌ :=
  joinMappingBridgeZeroSimplex p q (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (fun _ ↦ rfl)

/-- The right vertex `y` of `D` lying over `1 ∈ Δ[1]`. -/
@[expose]
def joinMappingBridgeRightVertex : (joinMappingBridge p q) _⦋0⦌ :=
  joinMappingBridgeOneSimplex p q (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (fun _ ↦ rfl)

@[simp]
theorem joinMappingBridgeLeftVertex_cut :
    (joinMappingBridgeLeftVertex p q).cut = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 :=
  rfl

@[simp]
theorem joinMappingBridgeRightVertex_cut :
    (joinMappingBridgeRightVertex p q).cut = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 :=
  rfl

/-- The two-object simplicial set `D` has no vertices other than `x` and `y`. -/
theorem joinMappingBridge_vertex_eq_or (v : (joinMappingBridge p q) _⦋0⦌) :
    v = joinMappingBridgeLeftVertex p q ∨ v = joinMappingBridgeRightVertex p q := by
  rcases fin_two_eq_zero_or_one (v.cut.toOrderHom 0) with h0 | h1
  · left
    apply joinMappingBridge_eq_of_cut_zero p q
    · ext i; fin_cases i; exact congrArg Fin.val h0
    · intro i; fin_cases i; exact h0
  · right
    apply joinMappingBridge_eq_of_cut_one p q
    · ext i; fin_cases i; exact congrArg Fin.val h1
    · intro i; fin_cases i; exact h1

/-- The two vertices `x` and `y` of `D` are distinct. -/
theorem joinMappingBridgeLeftVertex_ne_rightVertex :
    joinMappingBridgeLeftVertex p q ≠ joinMappingBridgeRightVertex p q := by
  intro h
  have hc := congrArg (fun v : JoinMappingBridgeSimplex p q ⦋0⦌ ↦ v.cut.toOrderHom 0) h
  rw [joinMappingBridgeLeftVertex_cut, joinMappingBridgeRightVertex_cut] at hc
  exact absurd hc (by decide)

/-- Discriminator: when `C` is terminal, `joinMappingBridgeProjection p q : D ⟶ Δ[1]` is an
isomorphism (not a terminal simplicial set). -/
theorem isIso_joinMappingBridgeProjection_of_isTerminal (hC : IsTerminal C) :
    IsIso (joinMappingBridgeProjection p q) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨n⟩
  rw [isIso_iff_bijective]
  constructor
  · intro x y hxy
    have hcut : x.cut = y.cut := SSet.stdSimplex.objEquiv.symm.injective hxy
    apply JoinMappingBridgeSimplex.ext_eq p q hcut
    exact hC.hom_ext _ _
  · intro s
    let cut : n ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv s
    refine ⟨JoinMappingBridgeSimplex.mkOfExt p q cut (hC.from _)
      (hC.hom_ext _ _) (hC.hom_ext _ _), ?_⟩
    exact Equiv.symm_apply_apply SSet.stdSimplex.objEquiv s

section Change

variable (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C')
  {p' : K' ⟶ C'} {q' : L' ⟶ C'} (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q')

/-- Action on a single simplex of `D` under `(a, b, c)`. -/
@[expose]
def joinMappingBridgeMapSimplex {n : SimplexCategory}
    (x : JoinMappingBridgeSimplex p q n) : JoinMappingBridgeSimplex p' q' n :=
  JoinMappingBridgeSimplex.mkOfExt p' q' x.cut
    (simplicialJoinBifunctor.map ((a ▷ _) ×ₘ (b ▷ _)) ≫ x.ext ≫ c)
    (by
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
      have hx : simplicialJoinInl _ _ ≫ x.ext = fst K _ ≫ p := x.left_eq
      rw [reassoc_of% hx, CartesianMonoidalCategory.whiskerRight_fst_assoc, hp])
    (by
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
      have hx : simplicialJoinInr _ _ ≫ x.ext = fst L _ ≫ q := x.right_eq
      rw [reassoc_of% hx, CartesianMonoidalCategory.whiskerRight_fst_assoc, hq])

@[simp]
theorem joinMappingBridgeMapSimplex_cut {n : SimplexCategory}
    (x : JoinMappingBridgeSimplex p q n) :
    (joinMappingBridgeMapSimplex p q a b c hp hq x).cut = x.cut :=
  rfl

@[simp]
theorem joinMappingBridgeMapSimplex_ext {n : SimplexCategory}
    (x : JoinMappingBridgeSimplex p q n) :
    (joinMappingBridgeMapSimplex p q a b c hp hq x).ext =
      simplicialJoinBifunctor.map ((a ▷ _) ×ₘ (b ▷ _)) ≫ x.ext ≫ c :=
  JoinMappingBridgeSimplex.mkOfExt_ext _ _ _ _ _ _

theorem joinMappingBridgeMapSimplex_restrict {m n : SimplexCategory} (f : m ⟶ n)
    (s : JoinMappingBridgeSimplex p q n) :
    joinMappingBridgeMapSimplex p q a b c hp hq (JoinMappingBridgeSimplex.restrict p q f s) =
      JoinMappingBridgeSimplex.restrict p' q' f (joinMappingBridgeMapSimplex p q a b c hp hq s) := by
  have hpre :
      simplicialJoinBifunctor.map
          ((a ▷ (cutLeftFiber.{u} (f ≫ s.cut) : SSet.{u})) ×ₘ
            (b ▷ (cutRightFiber.{u} (f ≫ s.cut) : SSet.{u}))) ≫
        cutJoinDomainMap K L f s.cut =
      cutJoinDomainMap K' L' f s.cut ≫
        simplicialJoinBifunctor.map
          ((a ▷ (cutLeftFiber.{u} s.cut : SSet.{u})) ×ₘ
            (b ▷ (cutRightFiber.{u} s.cut : SSet.{u}))) := by
    dsimp only [cutJoinDomainMap]
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg simplicialJoinBifunctor.map
    apply Prod.hom_ext
    · exact (whisker_exchange a (cutLeftFiberMap f s.cut)).symm
    · exact (whisker_exchange b (cutRightFiberMap f s.cut)).symm
  refine JoinMappingBridgeSimplex.ext_eq_of_cut p' q' (cut := f ≫ s.cut) rfl rfl
    (by
      rw [joinMappingBridgeMapSimplex_ext, JoinMappingBridgeSimplex.restrict_ext]
      dsimp only [JoinMappingBridgeSimplex.restrict_cut]
      exact (Category.id_comp _).symm)
    (by
      rw [JoinMappingBridgeSimplex.restrict_ext, joinMappingBridgeMapSimplex_ext]
      dsimp only [joinMappingBridgeMapSimplex_cut]
      exact (Category.id_comp _).symm) ?_
  rw [← Category.assoc, ← Category.assoc, hpre, Category.assoc, Category.assoc]

/-- Strict functorial action on the two-object simplicial set `D` under simultaneous diagram
restriction `a : K' ⟶ K`, `b : L' ⟶ L` and target postcomposition `c : C ⟶ C'`. -/
@[expose]
def joinMappingBridgeMap : joinMappingBridge p q ⟶ joinMappingBridge p' q' where
  app _ := ↾joinMappingBridgeMapSimplex p q a b c hp hq
  naturality _ _ f :=
    ConcreteCategory.hom_ext _ _ (joinMappingBridgeMapSimplex_restrict p q a b c hp hq f.unop)

@[simp]
theorem joinMappingBridgeMap_app {n : SimplexCategoryᵒᵖ}
    (x : JoinMappingBridgeSimplex p q n.unop) :
    (joinMappingBridgeMap p q a b c hp hq).app n x =
      joinMappingBridgeMapSimplex p q a b c hp hq x :=
  rfl

@[simp]
theorem joinMappingBridgeMap_projection :
    joinMappingBridgeMap p q a b c hp hq ≫ joinMappingBridgeProjection p' q' =
      joinMappingBridgeProjection p q := by
  ext n x
  rfl

@[simp]
theorem joinMappingBridgeMap_leftVertex :
    (joinMappingBridgeMap p q a b c hp hq).app (op ⦋0⦌) (joinMappingBridgeLeftVertex p q) =
      joinMappingBridgeLeftVertex p' q' :=
  joinMappingBridge_eq_of_cut_zero p' q' rfl (fun _ ↦ rfl)

@[simp]
theorem joinMappingBridgeMap_rightVertex :
    (joinMappingBridgeMap p q a b c hp hq).app (op ⦋0⦌) (joinMappingBridgeRightVertex p q) =
      joinMappingBridgeRightVertex p' q' :=
  joinMappingBridge_eq_of_cut_one p' q' rfl (fun _ ↦ rfl)

private theorem joinMappingBridgeMapSimplex_id {n : SimplexCategory}
    (s : JoinMappingBridgeSimplex p q n) :
    joinMappingBridgeMapSimplex p q (𝟙 K) (𝟙 L) (𝟙 C) (p' := p) (q' := q)
        (by simp) (by simp) s = s := by
  refine JoinMappingBridgeSimplex.ext_eq_of_cut p q (cut := s.cut) rfl rfl
    (by rw [joinMappingBridgeMapSimplex_ext]; exact (Category.id_comp _).symm)
    (Category.id_comp _).symm ?_
  rw [id_whiskerRight, id_whiskerRight, ← prod_id, simplicialJoinBifunctor.map_id,
    Category.id_comp, Category.comp_id]

@[simp]
theorem joinMappingBridgeMap_id :
    joinMappingBridgeMap p q (𝟙 K) (𝟙 L) (𝟙 C) (p' := p) (q' := q) (by simp) (by simp) = 𝟙 _ := by
  ext n x
  exact joinMappingBridgeMapSimplex_id p q x

private theorem joinMappingBridgeMapSimplex_comp {K'' L'' C'' : SSet.{u}}
    (a' : K'' ⟶ K') (b' : L'' ⟶ L') (c' : C' ⟶ C'')
    {p'' : K'' ⟶ C''} {q'' : L'' ⟶ C''}
    (hp' : a' ≫ p' ≫ c' = p'') (hq' : b' ≫ q' ≫ c' = q'')
    {n : SimplexCategory} (s : JoinMappingBridgeSimplex p q n) :
    joinMappingBridgeMapSimplex p' q' a' b' c' hp' hq'
        (joinMappingBridgeMapSimplex p q a b c hp hq s) =
      joinMappingBridgeMapSimplex p q (a' ≫ a) (b' ≫ b) (c ≫ c')
        (by simpa only [Category.assoc, reassoc_of% hp] using hp')
        (by simpa only [Category.assoc, reassoc_of% hq] using hq') s := by
  have hpre :
      simplicialJoinBifunctor.map
          ((a' ▷ (cutLeftFiber.{u} s.cut : SSet.{u})) ×ₘ
            (b' ▷ (cutRightFiber.{u} s.cut : SSet.{u}))) ≫
        simplicialJoinBifunctor.map
          ((a ▷ (cutLeftFiber.{u} s.cut : SSet.{u})) ×ₘ
            (b ▷ (cutRightFiber.{u} s.cut : SSet.{u}))) =
      simplicialJoinBifunctor.map
          (((a' ≫ a) ▷ (cutLeftFiber.{u} s.cut : SSet.{u})) ×ₘ
            ((b' ≫ b) ▷ (cutRightFiber.{u} s.cut : SSet.{u}))) := by
    rw [← Functor.map_comp]
    apply congrArg simplicialJoinBifunctor.map
    apply Prod.hom_ext <;> simp
  refine JoinMappingBridgeSimplex.ext_eq_of_cut p'' q'' (cut := s.cut) rfl rfl
    (by
      rw [joinMappingBridgeMapSimplex_ext, joinMappingBridgeMapSimplex_ext]
      dsimp only [joinMappingBridgeMapSimplex_cut]
      exact (Category.id_comp _).symm)
    (by
      rw [joinMappingBridgeMapSimplex_ext]
      exact (Category.id_comp _).symm) ?_
  rw [Category.assoc, ← Category.assoc, hpre, Category.assoc]

theorem joinMappingBridgeMap_comp {K'' L'' C'' : SSet.{u}}
    (a' : K'' ⟶ K') (b' : L'' ⟶ L') (c' : C' ⟶ C'')
    {p'' : K'' ⟶ C''} {q'' : L'' ⟶ C''}
    (hp' : a' ≫ p' ≫ c' = p'') (hq' : b' ≫ q' ≫ c' = q'') :
    joinMappingBridgeMap p q a b c hp hq ≫ joinMappingBridgeMap p' q' a' b' c' hp' hq' =
      joinMappingBridgeMap p q (a' ≫ a) (b' ≫ b) (c ≫ c')
        (by simpa only [Category.assoc, reassoc_of% hp] using hp')
        (by simpa only [Category.assoc, reassoc_of% hq] using hq') := by
  ext n x
  exact joinMappingBridgeMapSimplex_comp p q a b c hp hq a' b' c' hp' hq' x

end Change

/-! ### Opposite duality of the cut simplicial set `D` -/

section OppositeDuality

/-- Reverse a cut `s : n ⟶ ⦋1⦌` by reversing both the domain and the codomain `⦋1⦌`. -/
@[expose]
def cutRev {n : SimplexCategory} (cut : n ⟶ ⦋1⦌) : n ⟶ ⦋1⦌ :=
  SimplexCategory.rev.map cut

@[simp]
theorem cutRev_apply {n : SimplexCategory} (cut : n ⟶ ⦋1⦌) (i : Fin (n.len + 1)) :
    (cutRev cut).toOrderHom i = (cut.toOrderHom i.rev).rev :=
  rfl

@[simp]
theorem cutRev_cutRev {n : SimplexCategory} (cut : n ⟶ ⦋1⦌) :
    cutRev (cutRev cut) = cut := by
  ext i
  simp [cutRev]

theorem cutRev_comp {m n : SimplexCategory} (f : m ⟶ n) (cut : n ⟶ ⦋1⦌) :
    cutRev (SimplexCategory.rev.map f ≫ cut) = f ≫ cutRev cut := by
  ext i
  change ((cut.toOrderHom ((SimplexCategory.rev.map f).toOrderHom i.rev)).rev : ℕ) =
    (cut.toOrderHom (f.toOrderHom i).rev).rev
  have h : (SimplexCategory.rev.map f).toOrderHom i.rev = (f.toOrderHom i).rev := by
    change (f.toOrderHom i.rev.rev).rev = _
    rw [Fin.rev_rev]
  rw [h]

private theorem stdSimplex_objEquiv_op_map {n : SimplexCategory} {k l : SimplexCategoryᵒᵖ}
    (g : k ⟶ l) (α : (SSet.stdSimplex.{u}.obj n).obj k) :
    SSet.stdSimplex.objEquiv ((SSet.stdSimplex.obj n).map (SimplexCategory.rev.map g.unop).op α) =
      SimplexCategory.rev.map g.unop ≫ SSet.stdSimplex.objEquiv α :=
  rfl

/-- The left cut fiber of the reversed cut is isomorphic to the opposite of the right cut fiber. -/
@[expose]
def cutLeftFiberRevIso {n : SimplexCategory} (cut : n ⟶ ⦋1⦌) :
    (cutLeftFiber.{u} (cutRev cut) : SSet.{u}) ≅ (cutRightFiber.{u} cut : SSet.{u}).op where
  hom :=
    { app k := ↾fun ⟨α, hα⟩ ↦
        SSet.opObjEquiv.symm ⟨SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.rev.map (SSet.stdSimplex.objEquiv α)), fun i ↦ by
            have h := hα i.rev
            change (cut.toOrderHom ((SSet.stdSimplex.objEquiv α).toOrderHom i.rev).rev).rev = 0 at h
            have hi : cut.toOrderHom ((SSet.stdSimplex.objEquiv α).toOrderHom i.rev).rev = 1 := by
              rcases fin_two_eq_zero_or_one
                  (cut.toOrderHom ((SSet.stdSimplex.objEquiv α).toOrderHom i.rev).rev) with hc | hc
              · rw [hc] at h; exact absurd h (by decide)
              · exact hc
            change cut.toOrderHom ((SimplexCategory.rev.map (SSet.stdSimplex.objEquiv α)).toOrderHom i) = 1
            exact hi⟩
      naturality k l g := by
        apply ConcreteCategory.hom_ext
        intro ⟨α, _⟩
        apply SSet.opObjEquiv.injective
        apply Subtype.ext
        apply SSet.stdSimplex.objEquiv.injective
        ext i
        change ((SimplexCategory.rev.map (g.unop ≫ SSet.stdSimplex.objEquiv α)).toOrderHom i : ℕ) =
          ((SimplexCategory.rev.map g.unop ≫ SimplexCategory.rev.map (SSet.stdSimplex.objEquiv α)).toOrderHom i : ℕ)
        rw [Functor.map_comp] }
  inv :=
    { app k := ↾fun x ↦
        ⟨SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.rev.map (SSet.stdSimplex.objEquiv (SSet.opObjEquiv x).1)), fun i ↦ by
            have h := (SSet.opObjEquiv x).2 i.rev
            change cut.toOrderHom ((SSet.stdSimplex.objEquiv (SSet.opObjEquiv x).1).toOrderHom i.rev) = 1 at h
            change (cut.toOrderHom ((SSet.stdSimplex.objEquiv (SSet.opObjEquiv x).1).toOrderHom i.rev).rev.rev).rev = 0
            rw [Fin.rev_rev, h]; rfl⟩
      naturality k l g := by
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext
        apply SSet.stdSimplex.objEquiv.injective
        ext i
        change ((SimplexCategory.rev.map
            (SimplexCategory.rev.map g.unop ≫ SSet.stdSimplex.objEquiv (SSet.opObjEquiv x).1)).toOrderHom i : ℕ) =
          ((g.unop ≫ SimplexCategory.rev.map (SSet.stdSimplex.objEquiv (SSet.opObjEquiv x).1)).toOrderHom i : ℕ)
        rw [Functor.map_comp, rev_map_rev_map] }
  hom_inv_id := by
    ext k ⟨α, _⟩
    apply Subtype.ext
    apply SSet.stdSimplex.objEquiv.injective
    exact rev_map_rev_map _
  inv_hom_id := by
    apply SSet.hom_ext
    intro k
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.opObjEquiv.injective
    apply Subtype.ext
    apply SSet.stdSimplex.objEquiv.injective
    exact rev_map_rev_map _

/-- The right cut fiber of the reversed cut is isomorphic to the opposite of the left cut fiber. -/
@[expose]
def cutRightFiberRevIso {n : SimplexCategory} (cut : n ⟶ ⦋1⦌) :
    (cutRightFiber.{u} (cutRev cut) : SSet.{u}) ≅ (cutLeftFiber.{u} cut : SSet.{u}).op where
  hom :=
    { app k := ↾fun ⟨α, hα⟩ ↦
        SSet.opObjEquiv.symm ⟨SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.rev.map (SSet.stdSimplex.objEquiv α)), fun i ↦ by
            have h := hα i.rev
            change (cut.toOrderHom ((SSet.stdSimplex.objEquiv α).toOrderHom i.rev).rev).rev = 1 at h
            have hi : cut.toOrderHom ((SSet.stdSimplex.objEquiv α).toOrderHom i.rev).rev = 0 := by
              rcases fin_two_eq_zero_or_one
                  (cut.toOrderHom ((SSet.stdSimplex.objEquiv α).toOrderHom i.rev).rev) with hc | hc
              · exact hc
              · rw [hc] at h; exact absurd h (by decide)
            change cut.toOrderHom ((SimplexCategory.rev.map (SSet.stdSimplex.objEquiv α)).toOrderHom i) = 0
            exact hi⟩
      naturality k l g := by
        apply ConcreteCategory.hom_ext
        intro ⟨α, _⟩
        apply SSet.opObjEquiv.injective
        apply Subtype.ext
        apply SSet.stdSimplex.objEquiv.injective
        ext i
        change ((SimplexCategory.rev.map (g.unop ≫ SSet.stdSimplex.objEquiv α)).toOrderHom i : ℕ) =
          ((SimplexCategory.rev.map g.unop ≫ SimplexCategory.rev.map (SSet.stdSimplex.objEquiv α)).toOrderHom i : ℕ)
        rw [Functor.map_comp] }
  inv :=
    { app k := ↾fun x ↦
        ⟨SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.rev.map (SSet.stdSimplex.objEquiv (SSet.opObjEquiv x).1)), fun i ↦ by
            have h := (SSet.opObjEquiv x).2 i.rev
            change cut.toOrderHom ((SSet.stdSimplex.objEquiv (SSet.opObjEquiv x).1).toOrderHom i.rev) = 0 at h
            change (cut.toOrderHom ((SSet.stdSimplex.objEquiv (SSet.opObjEquiv x).1).toOrderHom i.rev).rev.rev).rev = 1
            rw [Fin.rev_rev, h]; rfl⟩
      naturality k l g := by
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext
        apply SSet.stdSimplex.objEquiv.injective
        ext i
        change ((SimplexCategory.rev.map
            (SimplexCategory.rev.map g.unop ≫ SSet.stdSimplex.objEquiv (SSet.opObjEquiv x).1)).toOrderHom i : ℕ) =
          ((g.unop ≫ SimplexCategory.rev.map (SSet.stdSimplex.objEquiv (SSet.opObjEquiv x).1)).toOrderHom i : ℕ)
        rw [Functor.map_comp, rev_map_rev_map] }
  hom_inv_id := by
    ext k ⟨α, _⟩
    apply Subtype.ext
    apply SSet.stdSimplex.objEquiv.injective
    exact rev_map_rev_map _
  inv_hom_id := by
    apply SSet.hom_ext
    intro k
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.opObjEquiv.injective
    apply Subtype.ext
    apply SSet.stdSimplex.objEquiv.injective
    exact rev_map_rev_map _

private theorem cutLeftFiberRevIso_naturality {m n : SimplexCategory} (f : m ⟶ n)
    (cut : n ⟶ ⦋1⦌) :
    cutLeftFiberMap.{u} f (cutRev cut) ≫ (cutLeftFiberRevIso cut).hom =
      eqToHom (congrArg (fun c ↦ (cutLeftFiber.{u} c : SSet.{u})) (cutRev_comp f cut).symm) ≫
        (cutLeftFiberRevIso (SimplexCategory.rev.map f ≫ cut)).hom ≫
        SSet.opFunctor.map (cutRightFiberMap.{u} (SimplexCategory.rev.map f) cut) := by
  ext k x
  apply SSet.opObjEquiv.injective
  apply Subtype.ext
  apply SSet.stdSimplex.objEquiv.injective
  have hv := cutLeftFiber_eqToHom_val (cutRev_comp f cut).symm k x
  let e : (cutLeftFiber.{u} (f ≫ cutRev cut) : SSet.{u}) ⟶
      (cutLeftFiber.{u} (cutRev (SimplexCategory.rev.map f ≫ cut)) : SSet.{u}) :=
    eqToHom (congrArg (fun c ↦ (cutLeftFiber.{u} c : SSet.{u})) (cutRev_comp f cut).symm)
  ext i
  change ((SimplexCategory.rev.map (SSet.stdSimplex.objEquiv x.1 ≫ f)).toOrderHom i : ℕ) =
    ((SimplexCategory.rev.map
      (SSet.stdSimplex.objEquiv (e.app k x).1) ≫ SimplexCategory.rev.map f).toOrderHom i : ℕ)
  rw [show (e.app k x).1 = x.1 from hv, Functor.map_comp]

private theorem cutRightFiberRevIso_naturality {m n : SimplexCategory} (f : m ⟶ n)
    (cut : n ⟶ ⦋1⦌) :
    cutRightFiberMap.{u} f (cutRev cut) ≫ (cutRightFiberRevIso cut).hom =
      eqToHom (congrArg (fun c ↦ (cutRightFiber.{u} c : SSet.{u})) (cutRev_comp f cut).symm) ≫
        (cutRightFiberRevIso (SimplexCategory.rev.map f ≫ cut)).hom ≫
        SSet.opFunctor.map (cutLeftFiberMap.{u} (SimplexCategory.rev.map f) cut) := by
  ext k x
  apply SSet.opObjEquiv.injective
  apply Subtype.ext
  apply SSet.stdSimplex.objEquiv.injective
  have hv := cutRightFiber_eqToHom_val (cutRev_comp f cut).symm k x
  let e : (cutRightFiber.{u} (f ≫ cutRev cut) : SSet.{u}) ⟶
      (cutRightFiber.{u} (cutRev (SimplexCategory.rev.map f ≫ cut)) : SSet.{u}) :=
    eqToHom (congrArg (fun c ↦ (cutRightFiber.{u} c : SSet.{u})) (cutRev_comp f cut).symm)
  ext i
  change ((SimplexCategory.rev.map (SSet.stdSimplex.objEquiv x.1 ≫ f)).toOrderHom i : ℕ) =
    ((SimplexCategory.rev.map
      (SSet.stdSimplex.objEquiv (e.app k x).1) ≫ SimplexCategory.rev.map f).toOrderHom i : ℕ)
  rw [show (e.app k x).1 = x.1 from hv, Functor.map_comp]

/-- The cut join domain of the reversed cut is isomorphic to the opposite of the original cut join
domain with `K` and `L` swapped. -/
@[expose]
def cutJoinDomainRevIso (K L : SSet.{u}) {n : SimplexCategory} (cut : n ⟶ ⦋1⦌) :
    cutJoinDomain L.op K.op (cutRev cut) ≅ (cutJoinDomain K L cut).op :=
  simplicialJoinBifunctor.mapIso
    (((Iso.refl L.op ⊗ᵢ cutLeftFiberRevIso cut) ≪≫ Functor.Monoidal.μIso SSet.opFunctor L _).prod
     ((Iso.refl K.op ⊗ᵢ cutRightFiberRevIso cut) ≪≫ Functor.Monoidal.μIso SSet.opFunctor K _)) ≪≫
    (joinOpIso (K ⊗ (cutLeftFiber.{u} cut : SSet.{u}))
      (L ⊗ (cutRightFiber.{u} cut : SSet.{u}))).symm

private theorem cutJoinDomainRevIso_inl (K L : SSet.{u}) {n : SimplexCategory} (cut : n ⟶ ⦋1⦌) :
    simplicialJoinInl _ _ ≫ (cutJoinDomainRevIso K L cut).hom =
      (L.op ◁ (cutLeftFiberRevIso cut).hom) ≫
        (Functor.Monoidal.μIso SSet.opFunctor L _).hom ≫
        SSet.opFunctor.map (simplicialJoinInr _ _) := by
  change simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map _ ≫ (joinOpIso _ _).inv = _
  rw [Iso.prod_hom, ← Category.assoc, simplicialJoinInl_naturality]
  simp only [Category.assoc, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom]
  congr 2
  apply (cancel_mono (joinOpIso _ _).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, joinOpIso_inr]

private theorem cutJoinDomainRevIso_inr (K L : SSet.{u}) {n : SimplexCategory} (cut : n ⟶ ⦋1⦌) :
    simplicialJoinInr _ _ ≫ (cutJoinDomainRevIso K L cut).hom =
      (K.op ◁ (cutRightFiberRevIso cut).hom) ≫
        (Functor.Monoidal.μIso SSet.opFunctor K _).hom ≫
        SSet.opFunctor.map (simplicialJoinInl _ _) := by
  change simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map _ ≫ (joinOpIso _ _).inv = _
  rw [Iso.prod_hom, ← Category.assoc, simplicialJoinInr_naturality]
  simp only [Category.assoc, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom]
  congr 2
  apply (cancel_mono (joinOpIso _ _).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, joinOpIso_inl]

private theorem cutJoinDomainRevIso_naturality (K L : SSet.{u}) {m n : SimplexCategory}
    (f : m ⟶ n) (cut : n ⟶ ⦋1⦌) :
    cutJoinDomainMap L.op K.op f (cutRev cut) ≫ (cutJoinDomainRevIso K L cut).hom =
      eqToHom (congrArg (cutJoinDomain L.op K.op) (cutRev_comp f cut).symm) ≫
        (cutJoinDomainRevIso K L (SimplexCategory.rev.map f ≫ cut)).hom ≫
        SSet.opFunctor.map (cutJoinDomainMap K L (SimplexCategory.rev.map f) cut) := by
  apply (cancel_mono (joinOpIso (K ⊗ (cutLeftFiber.{u} cut : SSet.{u}))
    (L ⊗ (cutRightFiber.{u} cut : SSet.{u}))).hom).1
  unfold cutJoinDomainMap
  rw [Category.assoc, Category.assoc, Category.assoc, joinOpIso_naturality]
  unfold cutJoinDomainRevIso
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [← eqToHom_cutJoinDomain L.op K.op (cutRev_comp f cut).symm,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply Prod.hom_ext
  · change (L.op ◁ cutLeftFiberMap f (cutRev cut)) ≫
        (L.op ◁ (cutLeftFiberRevIso cut).hom) ≫ (Functor.Monoidal.μIso SSet.opFunctor L _).hom =
      (L.op ◁ eqToHom (congrArg (fun c ↦ (cutLeftFiber.{u} c : SSet.{u})) (cutRev_comp f cut).symm)) ≫
        ((L.op ◁ (cutLeftFiberRevIso (SimplexCategory.rev.map f ≫ cut)).hom) ≫
          (Functor.Monoidal.μIso SSet.opFunctor L _).hom) ≫
        SSet.opFunctor.map (L ◁ cutRightFiberMap (SimplexCategory.rev.map f) cut)
    calc
      (L.op ◁ cutLeftFiberMap f (cutRev cut)) ≫
          (L.op ◁ (cutLeftFiberRevIso cut).hom) ≫ (Functor.Monoidal.μIso SSet.opFunctor L _).hom =
        (L.op ◁ (cutLeftFiberMap f (cutRev cut) ≫ (cutLeftFiberRevIso cut).hom)) ≫
          (Functor.Monoidal.μIso SSet.opFunctor L _).hom := by
            rw [← whiskerLeft_comp_assoc]
      _ = (L.op ◁ eqToHom (congrArg (fun c ↦ (cutLeftFiber.{u} c : SSet.{u})) (cutRev_comp f cut).symm)) ≫
          (L.op ◁ (cutLeftFiberRevIso (SimplexCategory.rev.map f ≫ cut)).hom) ≫
          (L.op ◁ SSet.opFunctor.map (cutRightFiberMap (SimplexCategory.rev.map f) cut)) ≫
          (Functor.Monoidal.μIso SSet.opFunctor L _).hom := by
            rw [cutLeftFiberRevIso_naturality, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc]
      _ = _ := by
            have hμ : (L.op ◁ SSet.opFunctor.map (cutRightFiberMap (SimplexCategory.rev.map f) cut)) ≫
                (Functor.Monoidal.μIso SSet.opFunctor L _).hom =
                (Functor.Monoidal.μIso SSet.opFunctor L _).hom ≫
                SSet.opFunctor.map (L ◁ cutRightFiberMap (SimplexCategory.rev.map f) cut) := by
              ext d ⟨l, v⟩; rfl
            rw [hμ]
            simp only [Category.assoc]
  · change (K.op ◁ cutRightFiberMap f (cutRev cut)) ≫
        (K.op ◁ (cutRightFiberRevIso cut).hom) ≫ (Functor.Monoidal.μIso SSet.opFunctor K _).hom =
      (K.op ◁ eqToHom (congrArg (fun c ↦ (cutRightFiber.{u} c : SSet.{u})) (cutRev_comp f cut).symm)) ≫
        ((K.op ◁ (cutRightFiberRevIso (SimplexCategory.rev.map f ≫ cut)).hom) ≫
          (Functor.Monoidal.μIso SSet.opFunctor K _).hom) ≫
        SSet.opFunctor.map (K ◁ cutLeftFiberMap (SimplexCategory.rev.map f) cut)
    calc
      (K.op ◁ cutRightFiberMap f (cutRev cut)) ≫
          (K.op ◁ (cutRightFiberRevIso cut).hom) ≫ (Functor.Monoidal.μIso SSet.opFunctor K _).hom =
        (K.op ◁ (cutRightFiberMap f (cutRev cut) ≫ (cutRightFiberRevIso cut).hom)) ≫
          (Functor.Monoidal.μIso SSet.opFunctor K _).hom := by
            rw [← whiskerLeft_comp_assoc]
      _ = (K.op ◁ eqToHom (congrArg (fun c ↦ (cutRightFiber.{u} c : SSet.{u})) (cutRev_comp f cut).symm)) ≫
          (K.op ◁ (cutRightFiberRevIso (SimplexCategory.rev.map f ≫ cut)).hom) ≫
          (K.op ◁ SSet.opFunctor.map (cutLeftFiberMap (SimplexCategory.rev.map f) cut)) ≫
          (Functor.Monoidal.μIso SSet.opFunctor K _).hom := by
            rw [cutRightFiberRevIso_naturality, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc]
      _ = _ := by
            have hμ : (K.op ◁ SSet.opFunctor.map (cutLeftFiberMap (SimplexCategory.rev.map f) cut)) ≫
                (Functor.Monoidal.μIso SSet.opFunctor K _).hom =
                (Functor.Monoidal.μIso SSet.opFunctor K _).hom ≫
                SSet.opFunctor.map (K ◁ cutLeftFiberMap (SimplexCategory.rev.map f) cut) := by
              ext d ⟨k, u⟩; rfl
            rw [hμ]
            simp only [Category.assoc]

private theorem opFunctor_μ_fst (A B : SSet.{u}) :
    (Functor.Monoidal.μIso SSet.opFunctor A B).hom ≫ SSet.opFunctor.map (fst A B) =
      fst A.op B.op := by
  ext d ⟨a, b⟩; rfl

private theorem simplicialJoinInl_eqToHom_cutJoinDomain {K L : SSet.{u}} {n : SimplexCategory}
    {c₁ c₂ : n ⟶ ⦋1⦌} (h : c₁ = c₂) :
    simplicialJoinInl _ _ ≫ eqToHom (congrArg (cutJoinDomain K L) h) =
      (K ◁ eqToHom (congrArg (fun c ↦ (cutLeftFiber.{u} c : SSet.{u})) h)) ≫
        simplicialJoinInl _ _ := by
  subst h; simp

private theorem simplicialJoinInr_eqToHom_cutJoinDomain {K L : SSet.{u}} {n : SimplexCategory}
    {c₁ c₂ : n ⟶ ⦋1⦌} (h : c₁ = c₂) :
    simplicialJoinInr _ _ ≫ eqToHom (congrArg (cutJoinDomain K L) h) =
      (L ◁ eqToHom (congrArg (fun c ↦ (cutRightFiber.{u} c : SSet.{u})) h)) ≫
        simplicialJoinInr _ _ := by
  subst h; simp

/-- Opposite duality action on a single simplex of `D(p, q)`. -/
@[expose]
def joinMappingBridgeOpSimplex {n : SimplexCategory}
    (s : JoinMappingBridgeSimplex p q n) :
    JoinMappingBridgeSimplex (SSet.opFunctor.map q) (SSet.opFunctor.map p) n :=
  JoinMappingBridgeSimplex.mkOfExt (SSet.opFunctor.map q) (SSet.opFunctor.map p)
    (cutRev s.cut)
    ((cutJoinDomainRevIso K L s.cut).hom ≫ SSet.opFunctor.map s.ext)
    (by
      rw [← Category.assoc, cutJoinDomainRevIso_inl, Category.assoc, Category.assoc,
        ← Functor.map_comp]
      have hs : simplicialJoinInr _ _ ≫ s.ext = fst L _ ≫ q := s.right_eq
      rw [hs, Functor.map_comp,
        ← Category.assoc (Functor.Monoidal.μIso SSet.opFunctor L _).hom, opFunctor_μ_fst,
        ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst])
    (by
      rw [← Category.assoc, cutJoinDomainRevIso_inr, Category.assoc, Category.assoc,
        ← Functor.map_comp]
      have hs : simplicialJoinInl _ _ ≫ s.ext = fst K _ ≫ p := s.left_eq
      rw [hs, Functor.map_comp,
        ← Category.assoc (Functor.Monoidal.μIso SSet.opFunctor K _).hom, opFunctor_μ_fst,
        ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst])

@[simp]
theorem joinMappingBridgeOpSimplex_cut {n : SimplexCategory}
    (s : JoinMappingBridgeSimplex p q n) :
    (joinMappingBridgeOpSimplex p q s).cut = cutRev s.cut :=
  rfl

@[simp]
theorem joinMappingBridgeOpSimplex_ext {n : SimplexCategory}
    (s : JoinMappingBridgeSimplex p q n) :
    (joinMappingBridgeOpSimplex p q s).ext =
      (cutJoinDomainRevIso K L s.cut).hom ≫ SSet.opFunctor.map s.ext :=
  JoinMappingBridgeSimplex.mkOfExt_ext _ _ _ _ _ _

/-- The canonical morphism `(D(p, q))^{op} ⟶ D(q^{op}, p^{op})`. -/
@[expose]
def joinMappingBridgeOpHom :
    (joinMappingBridge p q).op ⟶
      joinMappingBridge (SSet.opFunctor.map q) (SSet.opFunctor.map p) where
  app _ := ↾fun x ↦ joinMappingBridgeOpSimplex p q (SSet.opObjEquiv x)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    let s : JoinMappingBridgeSimplex p q _ := SSet.opObjEquiv x
    refine JoinMappingBridgeSimplex.ext_eq (SSet.opFunctor.map q) (SSet.opFunctor.map p)
      (cutRev_comp f.unop s.cut) ?_
    change (joinMappingBridgeOpSimplex p q
        (JoinMappingBridgeSimplex.restrict p q (SimplexCategory.rev.map f.unop) s)).ext =
      eqToHom (congrArg (cutJoinDomain L.op K.op) (cutRev_comp f.unop s.cut)) ≫
        (JoinMappingBridgeSimplex.restrict (SSet.opFunctor.map q) (SSet.opFunctor.map p) f.unop
          (joinMappingBridgeOpSimplex p q s)).ext
    rw [joinMappingBridgeOpSimplex_ext, JoinMappingBridgeSimplex.restrict_ext,
      JoinMappingBridgeSimplex.restrict_ext, joinMappingBridgeOpSimplex_ext]
    dsimp only [JoinMappingBridgeSimplex.restrict_cut, joinMappingBridgeOpSimplex_cut]
    rw [Functor.map_comp, ← Category.assoc (cutJoinDomainMap L.op K.op _ _),
      cutJoinDomainRevIso_naturality]
    simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

private def opFunctorPreimage {X Y : SSet.{u}} (f : X.op ⟶ Y.op) : X ⟶ Y :=
  SSet.opEquivalence.fullyFaithfulFunctor.preimage f

private theorem opFunctor_map_preimage {X Y : SSet.{u}} (f : X.op ⟶ Y.op) :
    SSet.opFunctor.map (opFunctorPreimage f) = f :=
  SSet.opEquivalence.fullyFaithfulFunctor.map_preimage f

private theorem opFunctor_map_injective {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : SSet.opFunctor.map f = SSet.opFunctor.map g) : f = g :=
  SSet.opEquivalence.fullyFaithfulFunctor.map_injective h

private def joinMappingBridgeOpInvSimplex {n : SimplexCategory}
    (y : JoinMappingBridgeSimplex (SSet.opFunctor.map q) (SSet.opFunctor.map p) n) :
    JoinMappingBridgeSimplex p q n :=
  JoinMappingBridgeSimplex.mkOfExt p q (cutRev y.cut)
    (opFunctorPreimage
      ((cutJoinDomainRevIso K L (cutRev y.cut)).inv ≫
        eqToHom (congrArg (cutJoinDomain L.op K.op) (cutRev_cutRev y.cut)) ≫ y.ext))
    (by
      apply opFunctor_map_injective
      rw [Functor.map_comp, opFunctor_map_preimage]
      apply (cancel_epi (Functor.Monoidal.μIso SSet.opFunctor K _).hom).1
      apply (cancel_epi (K.op ◁ (cutRightFiberRevIso (cutRev y.cut)).hom)).1
      have hinr := cutJoinDomainRevIso_inr K L (cutRev y.cut)
      rw [← reassoc_of% hinr, Iso.hom_inv_id_assoc]
      have hy : simplicialJoinInr _ _ ≫ y.ext = fst K.op _ ≫ SSet.opFunctor.map p := y.right_eq
      rw [reassoc_of% (simplicialJoinInr_eqToHom_cutJoinDomain (cutRev_cutRev y.cut)),
        hy, CartesianMonoidalCategory.whiskerLeft_fst_assoc, Functor.map_comp,
        ← Category.assoc (Functor.Monoidal.μIso SSet.opFunctor K _).hom, opFunctor_μ_fst,
        ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst])
    (by
      apply opFunctor_map_injective
      rw [Functor.map_comp, opFunctor_map_preimage]
      apply (cancel_epi (Functor.Monoidal.μIso SSet.opFunctor L _).hom).1
      apply (cancel_epi (L.op ◁ (cutLeftFiberRevIso (cutRev y.cut)).hom)).1
      have hinl := cutJoinDomainRevIso_inl K L (cutRev y.cut)
      rw [← reassoc_of% hinl, Iso.hom_inv_id_assoc]
      have hy : simplicialJoinInl _ _ ≫ y.ext = fst L.op _ ≫ SSet.opFunctor.map q := y.left_eq
      rw [reassoc_of% (simplicialJoinInl_eqToHom_cutJoinDomain (cutRev_cutRev y.cut)),
        hy, CartesianMonoidalCategory.whiskerLeft_fst_assoc, Functor.map_comp,
        ← Category.assoc (Functor.Monoidal.μIso SSet.opFunctor L _).hom, opFunctor_μ_fst,
        ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst])

private theorem joinMappingBridgeOpInvSimplex_cut {n : SimplexCategory}
    (y : JoinMappingBridgeSimplex (SSet.opFunctor.map q) (SSet.opFunctor.map p) n) :
    (joinMappingBridgeOpInvSimplex p q y).cut = cutRev y.cut :=
  rfl

private theorem joinMappingBridgeOpInvSimplex_ext {n : SimplexCategory}
    (y : JoinMappingBridgeSimplex (SSet.opFunctor.map q) (SSet.opFunctor.map p) n) :
    (joinMappingBridgeOpInvSimplex p q y).ext =
      opFunctorPreimage
        ((cutJoinDomainRevIso K L (cutRev y.cut)).inv ≫
          eqToHom (congrArg (cutJoinDomain L.op K.op) (cutRev_cutRev y.cut)) ≫ y.ext) :=
  JoinMappingBridgeSimplex.mkOfExt_ext _ _ _ _ _ _

instance isIso_joinMappingBridgeOpHom : IsIso (joinMappingBridgeOpHom p q) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  let invFun : (joinMappingBridge (SSet.opFunctor.map q) (SSet.opFunctor.map p)).obj n →
      (joinMappingBridge p q).op.obj n := fun y ↦
    SSet.opObjEquiv.symm (joinMappingBridgeOpInvSimplex p q y)
  refine Function.bijective_iff_has_inverse.2 ⟨invFun, ?_, ?_⟩
  · intro x
    apply SSet.opObjEquiv.injective
    let s : JoinMappingBridgeSimplex p q n.unop := SSet.opObjEquiv x
    refine JoinMappingBridgeSimplex.ext_eq p q (cutRev_cutRev s.cut) ?_
    apply opFunctor_map_injective
    change SSet.opFunctor.map
        (joinMappingBridgeOpInvSimplex p q (joinMappingBridgeOpSimplex p q s)).ext =
      SSet.opFunctor.map (eqToHom (congrArg (cutJoinDomain K L) (cutRev_cutRev s.cut)) ≫ s.ext)
    rw [joinMappingBridgeOpInvSimplex_ext]
    dsimp only [joinMappingBridgeOpInvSimplex_cut, joinMappingBridgeOpSimplex_cut]
    rw [opFunctor_map_preimage, joinMappingBridgeOpSimplex_ext, Functor.map_comp]
    apply (cancel_epi (cutJoinDomainRevIso K L (cutRev (cutRev s.cut))).hom).1
    rw [Iso.hom_inv_id_assoc]
    have hrev {c₁ c₂ : n.unop ⟶ ⦋1⦌} (h : c₁ = c₂) :
        eqToHom (congrArg (cutJoinDomain L.op K.op) (congrArg cutRev h)) ≫
          (cutJoinDomainRevIso K L c₂).hom =
        (cutJoinDomainRevIso K L c₁).hom ≫
          SSet.opFunctor.map (eqToHom (congrArg (cutJoinDomain K L) h)) := by
      subst h; simp
    rw [← Category.assoc, hrev (cutRev_cutRev s.cut), Category.assoc]
  · intro y
    let t : JoinMappingBridgeSimplex (SSet.opFunctor.map q) (SSet.opFunctor.map p) n.unop := y
    refine JoinMappingBridgeSimplex.ext_eq (SSet.opFunctor.map q) (SSet.opFunctor.map p)
      (cutRev_cutRev t.cut) ?_
    change (joinMappingBridgeOpSimplex p q (joinMappingBridgeOpInvSimplex p q t)).ext =
      eqToHom (congrArg (cutJoinDomain L.op K.op) (cutRev_cutRev t.cut)) ≫ t.ext
    rw [joinMappingBridgeOpSimplex_ext, joinMappingBridgeOpInvSimplex_ext]
    dsimp only [joinMappingBridgeOpInvSimplex_cut]
    rw [opFunctor_map_preimage]
    exact Iso.hom_inv_id_assoc _ _

/-- The simplicial opposite of the two-object bridge `D(p, q)` is strictly isomorphic to
`D(q^{op}, p^{op})`. -/
@[expose]
def joinMappingBridgeOpIso :
    (joinMappingBridge p q).op ≅
      joinMappingBridge (SSet.opFunctor.map q) (SSet.opFunctor.map p) :=
  asIso (joinMappingBridgeOpHom p q)

@[simp]
theorem joinMappingBridgeOpIso_hom_leftVertex :
    (joinMappingBridgeOpIso p q).hom.app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (joinMappingBridgeRightVertex p q)) =
      joinMappingBridgeLeftVertex (SSet.opFunctor.map q) (SSet.opFunctor.map p) := by
  apply joinMappingBridge_eq_of_cut_zero (SSet.opFunctor.map q) (SSet.opFunctor.map p)
  · ext i; fin_cases i; rfl
  · intro i; fin_cases i; rfl

@[simp]
theorem joinMappingBridgeOpIso_hom_rightVertex :
    (joinMappingBridgeOpIso p q).hom.app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (joinMappingBridgeLeftVertex p q)) =
      joinMappingBridgeRightVertex (SSet.opFunctor.map q) (SSet.opFunctor.map p) := by
  apply joinMappingBridge_eq_of_cut_one (SSet.opFunctor.map q) (SSet.opFunctor.map p)
  · ext i; fin_cases i; rfl
  · intro i; fin_cases i; rfl

private theorem joinMappingBridgeOpSimplex_naturality (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C')
    {p' : K' ⟶ C'} {q' : L' ⟶ C'} (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q')
    {n : SimplexCategory} (s : JoinMappingBridgeSimplex p q n) :
    joinMappingBridgeOpSimplex p' q' (joinMappingBridgeMapSimplex p q a b c hp hq s) =
      joinMappingBridgeMapSimplex (SSet.opFunctor.map q) (SSet.opFunctor.map p)
        (SSet.opFunctor.map b) (SSet.opFunctor.map a) (SSet.opFunctor.map c)
        (by rw [← Functor.map_comp, ← Functor.map_comp, hq])
        (by rw [← Functor.map_comp, ← Functor.map_comp, hp])
        (joinMappingBridgeOpSimplex p q s) := by
  have hpre :
      (cutJoinDomainRevIso K' L' s.cut).hom ≫
          SSet.opFunctor.map (simplicialJoinBifunctor.map
            ((a ▷ (cutLeftFiber.{u} s.cut : SSet.{u})) ×ₘ
              (b ▷ (cutRightFiber.{u} s.cut : SSet.{u})))) =
        simplicialJoinBifunctor.map
            ((SSet.opFunctor.map b ▷ (cutLeftFiber.{u} (cutRev s.cut) : SSet.{u})) ×ₘ
              (SSet.opFunctor.map a ▷ (cutRightFiber.{u} (cutRev s.cut) : SSet.{u}))) ≫
          (cutJoinDomainRevIso K L s.cut).hom := by
    apply (cancel_mono (joinOpIso _ _).hom).1
    rw [Category.assoc, joinOpIso_naturality]
    unfold cutJoinDomainRevIso
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg simplicialJoinBifunctor.map
    apply Prod.hom_ext
    · ext d ⟨l, v⟩; rfl
    · ext d ⟨k, u⟩; rfl
  refine JoinMappingBridgeSimplex.ext_eq_of_cut (SSet.opFunctor.map q') (SSet.opFunctor.map p')
    (cut := cutRev s.cut) rfl rfl
    (by
      rw [joinMappingBridgeOpSimplex_ext, joinMappingBridgeMapSimplex_ext]
      dsimp only [joinMappingBridgeMapSimplex_cut]
      exact (Category.id_comp _).symm)
    (by
      rw [joinMappingBridgeMapSimplex_ext, joinMappingBridgeOpSimplex_ext]
      dsimp only [joinMappingBridgeOpSimplex_cut]
      exact (Category.id_comp _).symm) ?_
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    hpre]
  simp only [Category.assoc]

theorem joinMappingBridgeOpIso_naturality (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C')
    {p' : K' ⟶ C'} {q' : L' ⟶ C'} (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q') :
    SSet.opFunctor.map (joinMappingBridgeMap p q a b c hp hq) ≫
        (joinMappingBridgeOpIso p' q').hom =
      (joinMappingBridgeOpIso p q).hom ≫
        joinMappingBridgeMap (SSet.opFunctor.map q) (SSet.opFunctor.map p)
          (SSet.opFunctor.map b) (SSet.opFunctor.map a) (SSet.opFunctor.map c)
          (by rw [← Functor.map_comp, ← Functor.map_comp, hq])
          (by rw [← Functor.map_comp, ← Functor.map_comp, hp]) := by
  ext n x
  exact joinMappingBridgeOpSimplex_naturality p q a b c hp hq (SSet.opObjEquiv x)

end OppositeDuality

/-! ### Strict identifications of `M` and `N` with `Hom^R_D(x, y)` and `Hom^L_D(x, y)` -/

section MappingSpaceIdentifications

/-- Canonical isomorphism `X ≅ X ⊗ Δ[0]`. -/
private def terminalRightUnitorIso (X : SSet.{u}) : X ≅ X ⊗ (Δ[0] : SSet.{u}) where
  hom := lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X)
  inv := fst X Δ[0]
  hom_inv_id := by simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The cut `⦋n + 0 + 1⦌ ⟶ ⦋1⦌` sending `0, …, n` to `0` and `n + 1` to `1`. -/
private def rightCut (n : SimplexCategory) : ⦋n.len + 0 + 1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ if i = Fin.last (n.len + 0 + 1) then 1 else 0, by
    intro i j hij
    by_cases hi : i = Fin.last (n.len + 0 + 1)
    · subst hi
      have hj : j = Fin.last (n.len + 0 + 1) := le_antisymm (Fin.le_last j) hij
      subst hj; simp
    · simp [hi]⟩

private theorem inl'_comp_rightCut (n : SimplexCategory) :
    AugmentedSimplexCategory.inl' n ⦋0⦌ ≫ rightCut n = SimplexCategory.const n ⦋1⦌ 0 := by
  ext i
  have hne : (AugmentedSimplexCategory.inl' n ⦋0⦌).toOrderHom i ≠ Fin.last (n.len + 0 + 1) := by
    intro h
    have hv := congrArg Fin.val h
    change i.val = n.len + 0 + 1 at hv
    omega
  change (if (AugmentedSimplexCategory.inl' n ⦋0⦌).toOrderHom i = Fin.last (n.len + 0 + 1)
    then (1 : Fin 2) else 0).val = 0
  simp [hne]

private theorem inr'_comp_rightCut (n : SimplexCategory) :
    AugmentedSimplexCategory.inr' n ⦋0⦌ ≫ rightCut n = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
  ext i
  fin_cases i
  have heq : (AugmentedSimplexCategory.inr' n ⦋0⦌).toOrderHom 0 = Fin.last (n.len + 0 + 1) := by
    ext; rfl
  change (if (AugmentedSimplexCategory.inr' n ⦋0⦌).toOrderHom 0 = Fin.last (n.len + 0 + 1)
    then (1 : Fin 2) else 0).val = 1
  simp [heq]

private theorem yonedaEquiv_symm_map_eq {X : SSet.{u}} {m n : SimplexCategory}
    (f : m ⟶ n) (x : X.obj (op n)) :
    SSet.yonedaEquiv.symm (X.map f.op x) = SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm x := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro α
  change X.map (SSet.stdSimplex.objEquiv α).op (X.map f.op x) =
    X.map (SSet.stdSimplex.objEquiv α ≫ f).op x
  rw [op_comp, Functor.map_comp]
  rfl

private theorem tensorHomOf_inl' {m n : SimplexCategory} (f : m ⟶ n) :
    AugmentedSimplexCategory.inl' m ⦋0⦌ ≫ AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌) =
      f ≫ AugmentedSimplexCategory.inl' n ⦋0⦌ :=
  SSet.stdSimplex.{0}.map_injective (by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      ← simplicialJoinStdIso_inl, Category.assoc, ← simplicialJoinStdIso_naturality,
      ← Category.assoc, simplicialJoinInl_naturality, Category.assoc, simplicialJoinStdIso_inl])

private theorem tensorHomOf_inr' {m n : SimplexCategory} (f : m ⟶ n) :
    AugmentedSimplexCategory.inr' m ⦋0⦌ ≫ AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌) =
      AugmentedSimplexCategory.inr' n ⦋0⦌ :=
  SSet.stdSimplex.{0}.map_injective (by
    rw [CategoryTheory.Functor.map_comp, ← simplicialJoinStdIso_inr, Category.assoc,
      ← simplicialJoinStdIso_naturality, ← Category.assoc, simplicialJoinInr_naturality,
      Category.assoc, CategoryTheory.Functor.map_id, Category.id_comp, simplicialJoinStdIso_inr])

private theorem tensorHomOf_comp_rightCut {m n : SimplexCategory} (f : m ⟶ n) :
    AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌) ≫ rightCut n = rightCut m := by
  ext i
  by_cases hi : i = Fin.last (m.len + 0 + 1)
  · subst hi
    have h1 : (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom
        (Fin.last (m.len + 0 + 1)) = Fin.last (n.len + 0 + 1) :=
      congrArg (fun g : ⦋0⦌ ⟶ ⦋n.len + 0 + 1⦌ ↦ g.toOrderHom 0) (tensorHomOf_inr' f)
    change (if (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom
        (Fin.last (m.len + 0 + 1)) = Fin.last (n.len + 0 + 1) then (1 : Fin 2) else 0).val =
      (if Fin.last (m.len + 0 + 1) = Fin.last (m.len + 0 + 1) then (1 : Fin 2) else 0).val
    simp [h1]
  · have hlt : i.val < m.len + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
      (fun h ↦ hi (Fin.ext h))
    let i₀ : Fin (m.len + 1) := ⟨i.val, hlt⟩
    have hi₀ : (AugmentedSimplexCategory.inl' m ⦋0⦌).toOrderHom i₀ = i := Fin.ext rfl
    have hval := congrArg (fun g : m ⟶ ⦋n.len + 0 + 1⦌ ↦ g.toOrderHom i₀) (tensorHomOf_inl' f)
    change (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom
        ((AugmentedSimplexCategory.inl' m ⦋0⦌).toOrderHom i₀) =
      (AugmentedSimplexCategory.inl' n ⦋0⦌).toOrderHom (f.toOrderHom i₀) at hval
    rw [hi₀] at hval
    have hne : (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom i ≠
        Fin.last (n.len + 0 + 1) := by
      rw [hval]
      intro h
      have hv := congrArg Fin.val h
      change (f.toOrderHom i₀).val = n.len + 0 + 1 at hv
      omega
    change (if (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom i =
        Fin.last (n.len + 0 + 1) then (1 : Fin 2) else 0).val =
      (if i = Fin.last (m.len + 0 + 1) then (1 : Fin 2) else 0).val
    simp [hi, hne]

private theorem rightCut_unique {n : SimplexCategory} (cut : ⦋n.len + 0 + 1⦌ ⟶ ⦋1⦌)
    (hl : AugmentedSimplexCategory.inl' n ⦋0⦌ ≫ cut = SimplexCategory.const n ⦋1⦌ 0)
    (hr : AugmentedSimplexCategory.inr' n ⦋0⦌ ≫ cut = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :
    cut = rightCut n := by
  ext i
  by_cases hi : i = Fin.last (n.len + 0 + 1)
  · subst hi
    have h := congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ ↦ (g.toOrderHom 0).val) hr
    have hinr : (AugmentedSimplexCategory.inr' n ⦋0⦌).toOrderHom 0 = Fin.last (n.len + 0 + 1) :=
      Fin.ext rfl
    change (cut.toOrderHom ((AugmentedSimplexCategory.inr' n ⦋0⦌).toOrderHom 0)).val = 1 at h
    rw [hinr] at h
    change (cut.toOrderHom (Fin.last (n.len + 0 + 1))).val =
      (if Fin.last (n.len + 0 + 1) = Fin.last (n.len + 0 + 1) then (1 : Fin 2) else 0).val
    simpa using h
  · have hlt : i.val < n.len + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
      (fun h ↦ hi (Fin.ext h))
    let i₀ : Fin (n.len + 1) := ⟨i.val, hlt⟩
    have h := congrArg (fun g : n ⟶ ⦋1⦌ ↦ (g.toOrderHom i₀).val) hl
    change (cut.toOrderHom i).val = 0 at h
    change (cut.toOrderHom i).val =
      (if i = Fin.last (n.len + 0 + 1) then (1 : Fin 2) else 0).val
    simpa [hi] using h

private def rightCutLeftFiberHom (n : SimplexCategory) :
    SSet.stdSimplex.{u}.obj n ⟶ (cutLeftFiber.{u} (rightCut n) : SSet.{u}) :=
  Subcomplex.lift (SSet.stdSimplex.map (AugmentedSimplexCategory.inl' n ⦋0⦌)) (by
    rintro ⟨d⟩ _ ⟨α, rfl⟩ j
    change ((SSet.stdSimplex.objEquiv α ≫ AugmentedSimplexCategory.inl' n ⦋0⦌ ≫
        rightCut n).toOrderHom j) = 0
    rw [inl'_comp_rightCut]
    rfl)

private instance isIso_rightCutLeftFiberHom (n : SimplexCategory) :
    IsIso (rightCutLeftFiberHom.{u} n) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨d⟩
  rw [isIso_iff_bijective]
  constructor
  · intro α β hαβ
    have h := congrArg Subtype.val hαβ
    have h' : SSet.stdSimplex.objEquiv α ≫ AugmentedSimplexCategory.inl' n ⦋0⦌ =
        SSet.stdSimplex.objEquiv β ≫ AugmentedSimplexCategory.inl' n ⦋0⦌ :=
      congrArg SSet.stdSimplex.objEquiv h
    apply SSet.stdSimplex.objEquiv.injective
    ext j
    exact congrArg (fun g : d ⟶ ⦋n.len + 0 + 1⦌ ↦ (g.toOrderHom j).val) h'
  · rintro ⟨β, hβ⟩
    let g : d ⟶ ⦋n.len + 0 + 1⦌ := SSet.stdSimplex.objEquiv β
    have hg : ∀ j, (g.toOrderHom j).val < n.len + 1 := fun j ↦ by
      have h0 : (rightCut n).toOrderHom (g.toOrderHom j) = 0 := hβ j
      have hne : g.toOrderHom j ≠ Fin.last (n.len + 0 + 1) := by
        intro heq
        rw [heq] at h0
        change (if Fin.last (n.len + 0 + 1) = Fin.last (n.len + 0 + 1) then (1 : Fin 2) else 0) = 0 at h0
        simp at h0
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (g.toOrderHom j).isLt) (fun h ↦ hne (Fin.ext h))
    let f : d ⟶ n := SimplexCategory.Hom.mk ⟨fun j ↦ ⟨(g.toOrderHom j).val, hg j⟩,
      fun i j hij ↦ g.toOrderHom.monotone hij⟩
    refine ⟨SSet.stdSimplex.objEquiv.symm f, Subtype.ext ?_⟩
    apply SSet.stdSimplex.objEquiv.injective
    ext j
    change ((f ≫ AugmentedSimplexCategory.inl' n ⦋0⦌).toOrderHom j).val = (g.toOrderHom j).val
    rfl

private def rightCutLeftFiberIso (n : SimplexCategory) :
    SSet.stdSimplex.{u}.obj n ≅ (cutLeftFiber.{u} (rightCut n) : SSet.{u}) :=
  asIso (rightCutLeftFiberHom.{u} n)

private def rightCutRightFiberHom (n : SimplexCategory) :
    (Δ[0] : SSet.{u}) ⟶ (cutRightFiber.{u} (rightCut n) : SSet.{u}) :=
  Subcomplex.lift (SSet.stdSimplex.map (AugmentedSimplexCategory.inr' n ⦋0⦌)) (by
    rintro ⟨d⟩ _ ⟨α, rfl⟩ j
    change ((SSet.stdSimplex.objEquiv α ≫ AugmentedSimplexCategory.inr' n ⦋0⦌ ≫
        rightCut n).toOrderHom j) = 1
    rw [inr'_comp_rightCut]
    rfl)

private instance isIso_rightCutRightFiberHom (n : SimplexCategory) :
    IsIso (rightCutRightFiberHom.{u} n) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨d⟩
  rw [isIso_iff_bijective]
  constructor
  · intro α β _
    exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  · rintro ⟨β, hβ⟩
    refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋0⦌ 0), Subtype.ext ?_⟩
    apply SSet.stdSimplex.objEquiv.injective
    ext j
    have h1 : (rightCut n).toOrderHom ((SSet.stdSimplex.objEquiv β).toOrderHom j) = 1 := hβ j
    have heq : (SSet.stdSimplex.objEquiv β).toOrderHom j = Fin.last (n.len + 0 + 1) := by
      by_contra hne
      change (if (SSet.stdSimplex.objEquiv β).toOrderHom j = Fin.last (n.len + 0 + 1)
        then (1 : Fin 2) else 0) = 1 at h1
      simp [hne] at h1
    change n.len + 0 + 1 = ((SSet.stdSimplex.objEquiv β).toOrderHom j).val
    rw [heq]; rfl

private def rightCutRightFiberIso (n : SimplexCategory) :
    (Δ[0] : SSet.{u}) ≅ (cutRightFiber.{u} (rightCut n) : SSet.{u}) :=
  asIso (rightCutRightFiberHom.{u} n)

private def rightCutJoinDomainIso (K L : SSet.{u}) (n : SimplexCategory) :
    simplicialJoin (SSet.stdSimplex.{u}.obj n ⊗ K) L ≅ cutJoinDomain K L (rightCut n) :=
  simplicialJoinBifunctor.mapIso
    (((β_ (SSet.stdSimplex.{u}.obj n) K) ≪≫ (Iso.refl K ⊗ᵢ rightCutLeftFiberIso.{u} n)).prod
      (terminalRightUnitorIso L ≪≫ (Iso.refl L ⊗ᵢ rightCutRightFiberIso.{u} n)))

private theorem rightCutJoinDomainIso_inl (K L : SSet.{u}) (n : SimplexCategory) :
    simplicialJoinInl (SSet.stdSimplex.{u}.obj n ⊗ K) L ≫ (rightCutJoinDomainIso K L n).hom =
      ((β_ (SSet.stdSimplex.{u}.obj n) K).hom ≫ (K ◁ (rightCutLeftFiberIso.{u} n).hom)) ≫
        simplicialJoinInl _ _ := by
  have h := simplicialJoinInl_naturality
    ((β_ (SSet.stdSimplex.{u}.obj n) K).hom ≫ (K ◁ (rightCutLeftFiberIso.{u} n).hom))
    ((terminalRightUnitorIso L).hom ≫ (L ◁ (rightCutRightFiberIso.{u} n).hom))
  convert h using 2
  unfold rightCutJoinDomainIso
  simp only [Functor.mapIso_hom, Iso.prod_hom, Iso.trans_hom]
  apply congrArg simplicialJoinBifunctor.map
  apply Prod.hom_ext <;> simp

private theorem rightCutJoinDomainIso_inr (K L : SSet.{u}) (n : SimplexCategory) :
    simplicialJoinInr (SSet.stdSimplex.{u}.obj n ⊗ K) L ≫ (rightCutJoinDomainIso K L n).hom =
      ((terminalRightUnitorIso L).hom ≫ (L ◁ (rightCutRightFiberIso.{u} n).hom)) ≫
        simplicialJoinInr _ _ := by
  have h := simplicialJoinInr_naturality
    ((β_ (SSet.stdSimplex.{u}.obj n) K).hom ≫ (K ◁ (rightCutLeftFiberIso.{u} n).hom))
    ((terminalRightUnitorIso L).hom ≫ (L ◁ (rightCutRightFiberIso.{u} n).hom))
  convert h using 2
  unfold rightCutJoinDomainIso
  simp only [Functor.mapIso_hom, Iso.prod_hom, Iso.trans_hom]
  apply congrArg simplicialJoinBifunctor.map
  apply Prod.hom_ext <;> simp

private theorem rightCutJoinDomainIso_naturality_simplex (K L : SSet.{u})
    {m n : SimplexCategory} (f : m ⟶ n) :
    simplicialJoinBifunctor.map ((SSet.stdSimplex.map f ▷ K) ×ₘ 𝟙 L) ≫
        (rightCutJoinDomainIso K L n).hom =
      (rightCutJoinDomainIso K L m).hom ≫
        eqToHom (congrArg (cutJoinDomain K L) (tensorHomOf_comp_rightCut f).symm) ≫
          cutJoinDomainMap K L (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)) (rightCut n) := by
  have hL : SSet.stdSimplex.map f ≫ (rightCutLeftFiberIso.{u} n).hom =
      (rightCutLeftFiberIso.{u} m).hom ≫
        eqToHom (congrArg (fun c ↦ (cutLeftFiber.{u} c : SSet.{u})) (tensorHomOf_comp_rightCut f).symm) ≫
          cutLeftFiberMap (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)) (rightCut n) := by
    apply (cancel_mono (cutLeftFiber.{u} (rightCut n)).ι).1
    apply SSet.hom_ext
    rintro ⟨d⟩
    apply ConcreteCategory.hom_ext
    intro α
    have h1 := congrArg (fun g : m ⟶ ⦋n.len + 0 + 1⦌ ↦
      (SSet.stdSimplex.map g).app (op d) α) (tensorHomOf_inl' f)
    have hval := cutLeftFiber_eqToHom_val (tensorHomOf_comp_rightCut f).symm (op d)
      ((rightCutLeftFiberIso.{u} m).hom.app (op d) α)
    change (SSet.stdSimplex.map (AugmentedSimplexCategory.inl' n ⦋0⦌)).app (op d)
        ((SSet.stdSimplex.map f).app (op d) α) =
      (SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌))).app (op d)
        ((eqToHom (congrArg (fun c ↦ (cutLeftFiber.{u} c : SSet.{u}))
          (tensorHomOf_comp_rightCut f).symm)).app (op d)
          ((rightCutLeftFiberIso.{u} m).hom.app (op d) α)).1
    rw [hval]
    change (SSet.stdSimplex.map (f ≫ AugmentedSimplexCategory.inl' n ⦋0⦌)).app (op d) α =
      (SSet.stdSimplex.map (AugmentedSimplexCategory.inl' m ⦋0⦌ ≫
        AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌))).app (op d) α
    exact h1.symm
  have hR : (rightCutRightFiberIso.{u} n).hom =
      (rightCutRightFiberIso.{u} m).hom ≫
        eqToHom (congrArg (fun c ↦ (cutRightFiber.{u} c : SSet.{u})) (tensorHomOf_comp_rightCut f).symm) ≫
          cutRightFiberMap (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)) (rightCut n) := by
    apply (cancel_mono (cutRightFiber.{u} (rightCut n)).ι).1
    apply SSet.hom_ext
    rintro ⟨d⟩
    apply ConcreteCategory.hom_ext
    intro α
    have h1 := congrArg (fun g : ⦋0⦌ ⟶ ⦋n.len + 0 + 1⦌ ↦
      (SSet.stdSimplex.map g).app (op d) α) (tensorHomOf_inr' f)
    have hval := cutRightFiber_eqToHom_val (tensorHomOf_comp_rightCut f).symm (op d)
      ((rightCutRightFiberIso.{u} m).hom.app (op d) α)
    change (SSet.stdSimplex.map (AugmentedSimplexCategory.inr' n ⦋0⦌)).app (op d) α =
      (SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌))).app (op d)
        ((eqToHom (congrArg (fun c ↦ (cutRightFiber.{u} c : SSet.{u}))
          (tensorHomOf_comp_rightCut f).symm)).app (op d)
          ((rightCutRightFiberIso.{u} m).hom.app (op d) α)).1
    rw [hval]
    change (SSet.stdSimplex.map (AugmentedSimplexCategory.inr' n ⦋0⦌)).app (op d) α =
      (SSet.stdSimplex.map (AugmentedSimplexCategory.inr' m ⦋0⦌ ≫
        AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌))).app (op d) α
    exact h1.symm
  rw [← eqToHom_cutJoinDomain K L (tensorHomOf_comp_rightCut f).symm]
  unfold rightCutJoinDomainIso cutJoinDomainMap
  simp only [Functor.mapIso_hom, Iso.prod_hom, Iso.trans_hom, ← Functor.map_comp]
  apply congrArg simplicialJoinBifunctor.map
  apply Prod.hom_ext
  · change (SSet.stdSimplex.map f ▷ K) ≫ (β_ (SSet.stdSimplex.obj n) K).hom ≫
        (K ◁ (rightCutLeftFiberIso.{u} n).hom) =
      ((β_ (SSet.stdSimplex.obj m) K).hom ≫ (K ◁ (rightCutLeftFiberIso.{u} m).hom)) ≫
        (K ◁ eqToHom _) ≫ (K ◁ cutLeftFiberMap _ _)
    have hbraid : (SSet.stdSimplex.map f ▷ K) ≫ (β_ (SSet.stdSimplex.obj n) K).hom =
        (β_ (SSet.stdSimplex.obj m) K).hom ≫ (K ◁ SSet.stdSimplex.map f) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨α, k⟩; rfl
    rw [← Category.assoc, hbraid, Category.assoc, ← whiskerLeft_comp, hL,
      whiskerLeft_comp, whiskerLeft_comp, Category.assoc]
  · change 𝟙 L ≫ (terminalRightUnitorIso L).hom ≫ (L ◁ (rightCutRightFiberIso.{u} n).hom) =
      ((terminalRightUnitorIso L).hom ≫ (L ◁ (rightCutRightFiberIso.{u} m).hom)) ≫
        (L ◁ eqToHom _) ≫ (L ◁ cutRightFiberMap _ _)
    rw [Category.id_comp, hR, whiskerLeft_comp, whiskerLeft_comp, Category.assoc]

private theorem rightCutJoinDomainIso_naturality_params {K' L' : SSet.{u}}
    (a : K' ⟶ K) (b : L' ⟶ L) (n : SimplexCategory) :
    simplicialJoinBifunctor.map ((SSet.stdSimplex.{u}.obj n ◁ a) ×ₘ b) ≫
        (rightCutJoinDomainIso K L n).hom =
      (rightCutJoinDomainIso K' L' n).hom ≫
        simplicialJoinBifunctor.map
          ((a ▷ (cutLeftFiber.{u} (rightCut n) : SSet.{u})) ×ₘ
            (b ▷ (cutRightFiber.{u} (rightCut n) : SSet.{u}))) := by
  unfold rightCutJoinDomainIso
  simp only [Functor.mapIso_hom, Iso.prod_hom, Iso.trans_hom, ← Functor.map_comp]
  apply congrArg simplicialJoinBifunctor.map
  apply Prod.hom_ext
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨α, k⟩; rfl
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro l
    change (b.app d l, (rightCutRightFiberIso.{u} n).hom.app d _) =
      (b.app d l, (rightCutRightFiberIso.{u} n).hom.app d _)
    rfl

private def joinLeftToBridgeSimplex {n : SimplexCategory}
    (x : (joinLeftMapping p q).obj (op n)) :
    (joinMappingBridge p q).obj (op ⦋n.len + 0 + 1⦌) :=
  let f := joinLeftMappingHomEquiv p q (SSet.stdSimplex.obj n) (SSet.yonedaEquiv.symm x)
  JoinMappingBridgeSimplex.mkOfExt p q (rightCut n)
    ((rightCutJoinDomainIso K L n).inv ≫ f.val)
    (by
      apply (cancel_epi (K ◁ (rightCutLeftFiberIso.{u} n).hom)).1
      apply (cancel_epi (β_ (SSet.stdSimplex.{u}.obj n) K).hom).1
      rw [← Category.assoc, ← Category.assoc, ← rightCutJoinDomainIso_inl, Category.assoc,
        Iso.hom_inv_id_assoc, f.property.1]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl)
    (by
      apply (cancel_epi (L ◁ (rightCutRightFiberIso.{u} n).hom)).1
      apply (cancel_epi (terminalRightUnitorIso L).hom).1
      rw [← Category.assoc, ← Category.assoc, ← rightCutJoinDomainIso_inr, Category.assoc,
        Iso.hom_inv_id_assoc, f.property.2]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro l; rfl)

private theorem joinLeftToBridgeSimplex_cut {n : SimplexCategory}
    (x : (joinLeftMapping p q).obj (op n)) :
    (joinLeftToBridgeSimplex p q x).cut = rightCut n :=
  rfl

private theorem joinLeftToBridgeSimplex_ext {n : SimplexCategory}
    (x : (joinLeftMapping p q).obj (op n)) :
    (joinLeftToBridgeSimplex p q x).ext =
      (rightCutJoinDomainIso K L n).inv ≫
        (joinLeftMappingHomEquiv p q (SSet.stdSimplex.obj n) (SSet.yonedaEquiv.symm x)).val := by
  unfold joinLeftToBridgeSimplex
  exact JoinMappingBridgeSimplex.mkOfExt_ext _ _ _ _ _ _

private theorem eqToHom_joinLeftToBridgeSimplex_ext {n : SimplexCategory}
    (x : (joinLeftMapping p q).obj (op n)) :
    eqToHom (congrArg (cutJoinDomain K L) (joinLeftToBridgeSimplex_cut p q x).symm) ≫
      (joinLeftToBridgeSimplex p q x).ext =
      (rightCutJoinDomainIso K L n).inv ≫
        (joinLeftMappingHomEquiv p q (SSet.stdSimplex.obj n) (SSet.yonedaEquiv.symm x)).val := by
  unfold joinLeftToBridgeSimplex
  exact (Category.id_comp _).trans (JoinMappingBridgeSimplex.mkOfExt_ext _ _ _ _ _ _)

private theorem joinMappingBridge_map_eq {m n : SimplexCategory} (f : m ⟶ n)
    (s : (joinMappingBridge p q).obj (op n)) :
    (joinMappingBridge p q).map f.op s = JoinMappingBridgeSimplex.restrict p q f s :=
  rfl

private theorem eqToHom_ext_eq_of_ext {n : SimplexCategory} {c₁ c₂ : n ⟶ ⦋1⦌}
    {s₁ s₂ : JoinMappingBridgeSimplex p q n}
    (h₁ : s₁.cut = c₁) (h₂ : s₂.cut = c₂) (hc : c₁ = c₂)
    {e₁ : cutJoinDomain K L c₁ ⟶ C} {e₂ : cutJoinDomain K L c₂ ⟶ C}
    (he₁ : s₁.ext = eqToHom (congrArg (cutJoinDomain K L) h₁) ≫ e₁)
    (he₂ : s₂.ext = eqToHom (congrArg (cutJoinDomain K L) h₂) ≫ e₂)
    (he : e₁ = eqToHom (congrArg (cutJoinDomain K L) hc) ≫ e₂) : s₁ = s₂ := by
  refine JoinMappingBridgeSimplex.ext_eq p q (h₁.trans (hc.trans h₂.symm)) ?_
  rw [he₁, he₂, he, ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_trans]

private theorem yonedaEquiv_symm_comp_app {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {n : SimplexCategory} (x : X.obj (op n)) :
    SSet.yonedaEquiv.symm ((f ≫ g).app (op n) x) =
      SSet.yonedaEquiv.symm (f.app (op n) x) ≫ g := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- Build an `n`-simplex of `Hom^R_D(x, y)` from an `n`-simplex of `M = joinLeftMapping p q`. -/
private def joinLeftToBridgeRightSimplex {n : SimplexCategory}
    (x : (joinLeftMapping p q).obj (op n)) :
    (rightMappingSpace (joinMappingBridgeLeftVertex p q)
      (joinMappingBridgeRightVertex p q)).obj (op n) :=
  let a : simplicialJoin (SSet.stdSimplex.obj n) (Δ[0] : SSet.{u}) ⟶ joinMappingBridge p q :=
    (simplicialJoinStdIso n.len 0).hom ≫ SSet.yonedaEquiv.symm (joinLeftToBridgeSimplex p q x)
  SSet.yonedaEquiv <| (rightMappingSpaceHomEquiv (SSet.stdSimplex.obj n)
      (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)).symm
    ⟨a, by
      rw [← Category.assoc, simplicialJoinStdIso_inl]
      apply SSet.hom_ext
      rintro ⟨d⟩
      apply ConcreteCategory.hom_ext
      intro α
      refine joinMappingBridge_eq_of_cut_zero p q ?_ ?_
      · ext j
        change ((SSet.stdSimplex.objEquiv α ≫ AugmentedSimplexCategory.inl' n ⦋0⦌ ≫
            rightCut n).toOrderHom j).val = 0
        rw [inl'_comp_rightCut]; rfl
      · intro j
        change (SSet.stdSimplex.objEquiv α ≫ AugmentedSimplexCategory.inl' n ⦋0⦌ ≫
            rightCut n).toOrderHom j = 0
        rw [inl'_comp_rightCut]; rfl,
      by
        rw [← Category.assoc, simplicialJoinStdIso_inr]
        apply SSet.hom_ext
        rintro ⟨d⟩
        apply ConcreteCategory.hom_ext
        intro α
        refine joinMappingBridge_eq_of_cut_one p q ?_ ?_
        · ext j
          change ((SSet.stdSimplex.objEquiv α ≫ AugmentedSimplexCategory.inr' n ⦋0⦌ ≫
              rightCut n).toOrderHom j).val = 1
          rw [inr'_comp_rightCut]; rfl
        · intro j
          change (SSet.stdSimplex.objEquiv α ≫ AugmentedSimplexCategory.inr' n ⦋0⦌ ≫
              rightCut n).toOrderHom j = 1
          rw [inr'_comp_rightCut]; rfl⟩

private theorem joinLeftToBridgeRightSimplex_val {n : SimplexCategory}
    (x : (joinLeftMapping p q).obj (op n)) :
    (simplicialJoinStdIso n.len 0).inv ≫
        (rightMappingSpaceHomEquiv (SSet.stdSimplex.obj n)
          (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)
          (SSet.yonedaEquiv.symm (joinLeftToBridgeRightSimplex p q x))).val =
      SSet.yonedaEquiv.symm (joinLeftToBridgeSimplex p q x) := by
  unfold joinLeftToBridgeRightSimplex
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]

private theorem restrict_ext_of_ext {m n : SimplexCategory} (g : m ⟶ n)
    {s₀ : JoinMappingBridgeSimplex p q n} {c : n ⟶ ⦋1⦌} (hc : s₀.cut = c)
    {e : cutJoinDomain K L c ⟶ C}
    (hs₀ : s₀.ext = eqToHom (congrArg (cutJoinDomain K L) hc) ≫ e) :
    (JoinMappingBridgeSimplex.restrict p q g s₀).ext =
      eqToHom (congrArg (cutJoinDomain K L)
        ((JoinMappingBridgeSimplex.restrict_cut p q g s₀).trans (congrArg (g ≫ ·) hc))) ≫
        cutJoinDomainMap K L g c ≫ e := by
  rcases s₀ with ⟨cs, vs, hls, hrs⟩
  dsimp only at hc hs₀
  subst hc
  rw [eqToHom_refl, Category.id_comp] at hs₀
  have h1 : (JoinMappingBridgeSimplex.restrict p q g ⟨cs, vs, hls, hrs⟩).ext =
      cutJoinDomainMap K L g cs ≫ JoinMappingBridgeSimplex.ext p q ⟨cs, vs, hls, hrs⟩ :=
    JoinMappingBridgeSimplex.restrict_ext p q g ⟨cs, vs, hls, hrs⟩
  exact (h1.trans (congrArg _ hs₀)).trans (Category.id_comp _).symm

private theorem rightCutJoinDomainIso_inv_naturality_simplex (K L : SSet.{u})
    {m n : SimplexCategory} (f : m ⟶ n) :
    (rightCutJoinDomainIso K L m).inv ≫
        simplicialJoinBifunctor.map ((SSet.stdSimplex.map f ▷ K) ×ₘ 𝟙 L) =
      eqToHom (congrArg (cutJoinDomain K L) (tensorHomOf_comp_rightCut f).symm) ≫
        cutJoinDomainMap K L (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)) (rightCut n) ≫
          (rightCutJoinDomainIso K L n).inv := by
  apply (cancel_epi (rightCutJoinDomainIso K L m).hom).1
  apply (cancel_mono (rightCutJoinDomainIso K L n).hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact rightCutJoinDomainIso_naturality_simplex K L f

private theorem joinLeftToBridgeSimplex_map {m n : SimplexCategory} (f : m ⟶ n)
    (x : (joinLeftMapping p q).obj (op n)) :
    joinLeftToBridgeSimplex p q ((joinLeftMapping p q).map f.op x) =
      JoinMappingBridgeSimplex.restrict p q (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌))
        (joinLeftToBridgeSimplex p q x) := by
  have h₁ : (joinLeftToBridgeSimplex p q ((joinLeftMapping p q).map f.op x)).cut = rightCut m :=
    joinLeftToBridgeSimplex_cut p q _
  have h₂ : (JoinMappingBridgeSimplex.restrict p q (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌))
      (joinLeftToBridgeSimplex p q x)).cut =
      AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌) ≫ rightCut n :=
    (JoinMappingBridgeSimplex.restrict_cut p q _ (joinLeftToBridgeSimplex p q x)).trans
      (congrArg (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌) ≫ ·)
        (joinLeftToBridgeSimplex_cut p q x))
  have he₁ : (joinLeftToBridgeSimplex p q ((joinLeftMapping p q).map f.op x)).ext =
      eqToHom (congrArg (cutJoinDomain K L) h₁) ≫
        ((rightCutJoinDomainIso K L m).inv ≫
          (joinLeftMappingHomEquiv p q (SSet.stdSimplex.obj m)
            (SSet.yonedaEquiv.symm ((joinLeftMapping p q).map f.op x))).val) := by
    rw [← eqToHom_joinLeftToBridgeSimplex_ext, ← Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp]
  have he₂ : (JoinMappingBridgeSimplex.restrict p q (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌))
      (joinLeftToBridgeSimplex p q x)).ext =
      eqToHom (congrArg (cutJoinDomain K L) h₂) ≫
        (cutJoinDomainMap K L (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)) (rightCut n) ≫
          (rightCutJoinDomainIso K L n).inv ≫
            (joinLeftMappingHomEquiv p q (SSet.stdSimplex.obj n) (SSet.yonedaEquiv.symm x)).val) := by
    have hs₀ : (joinLeftToBridgeSimplex p q x).ext =
        eqToHom (congrArg (cutJoinDomain K L) (joinLeftToBridgeSimplex_cut p q x)) ≫
          ((rightCutJoinDomainIso K L n).inv ≫
            (joinLeftMappingHomEquiv p q (SSet.stdSimplex.obj n) (SSet.yonedaEquiv.symm x)).val) := by
      rw [← eqToHom_joinLeftToBridgeSimplex_ext, ← Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp]
    exact restrict_ext_of_ext p q (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌))
      (joinLeftToBridgeSimplex_cut p q x) hs₀
  have he : (rightCutJoinDomainIso K L m).inv ≫
        (joinLeftMappingHomEquiv p q (SSet.stdSimplex.obj m)
          (SSet.yonedaEquiv.symm ((joinLeftMapping p q).map f.op x))).val =
      eqToHom (congrArg (cutJoinDomain K L) (tensorHomOf_comp_rightCut f).symm) ≫
        (cutJoinDomainMap K L (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)) (rightCut n) ≫
          (rightCutJoinDomainIso K L n).inv ≫
            (joinLeftMappingHomEquiv p q (SSet.stdSimplex.obj n) (SSet.yonedaEquiv.symm x)).val) := by
    have hfx : SSet.yonedaEquiv.symm ((joinLeftMapping p q).map f.op x) =
        SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm x :=
      yonedaEquiv_symm_map_eq f x
    have hstep1 : (joinLeftMappingHomEquiv p q (SSet.stdSimplex.obj m)
        (SSet.yonedaEquiv.symm ((joinLeftMapping p q).map f.op x))).val =
        simplicialJoinBifunctor.map ((SSet.stdSimplex.map f ▷ K) ×ₘ 𝟙 L) ≫
          (joinLeftMappingHomEquiv p q (SSet.stdSimplex.obj n) (SSet.yonedaEquiv.symm x)).val :=
      (congrArg (fun g ↦ (joinLeftMappingHomEquiv p q (SSet.stdSimplex.obj m) g).val) hfx).trans
        (joinLeftMappingHomEquiv_naturality p q (SSet.stdSimplex.map f) (SSet.yonedaEquiv.symm x))
    rw [hstep1, ← Category.assoc, rightCutJoinDomainIso_inv_naturality_simplex, Category.assoc,
      Category.assoc]
  refine JoinMappingBridgeSimplex.ext_eq p q
    (h₁.trans ((tensorHomOf_comp_rightCut f).symm.trans h₂.symm)) ?_
  rw [he₁, he₂, he]
  simp only [← Category.assoc, eqToHom_trans]

private theorem joinLeftToBridgeRightSimplex_map {m n : SimplexCategory} (f : m ⟶ n)
    (x : (joinLeftMapping p q).obj (op n)) :
    joinLeftToBridgeRightSimplex p q ((joinLeftMapping p q).map f.op x) =
      (rightMappingSpace (joinMappingBridgeLeftVertex p q)
        (joinMappingBridgeRightVertex p q)).map f.op
        (joinLeftToBridgeRightSimplex p q x) := by
  apply SSet.yonedaEquiv.symm.injective
  apply (rightMappingSpaceHomEquiv (SSet.stdSimplex.obj m)
    (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)).injective
  apply Subtype.ext
  apply (cancel_epi (simplicialJoinStdIso m.len 0).inv).1
  have hLHS := joinLeftToBridgeRightSimplex_val p q ((joinLeftMapping p q).map f.op x)
  have hRHS : (simplicialJoinStdIso m.len 0).inv ≫
      (rightMappingSpaceHomEquiv _ _ _ (SSet.yonedaEquiv.symm
        ((rightMappingSpace (joinMappingBridgeLeftVertex p q)
          (joinMappingBridgeRightVertex p q)).map f.op
          (joinLeftToBridgeRightSimplex p q x)))).val =
      SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)) ≫
        (simplicialJoinStdIso n.len 0).inv ≫
          (rightMappingSpaceHomEquiv _ _ _
            (SSet.yonedaEquiv.symm (joinLeftToBridgeRightSimplex p q x))).val := by
    have hf : SSet.yonedaEquiv.symm
        ((rightMappingSpace (joinMappingBridgeLeftVertex p q)
          (joinMappingBridgeRightVertex p q)).map f.op (joinLeftToBridgeRightSimplex p q x)) =
        SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm (joinLeftToBridgeRightSimplex p q x) :=
      yonedaEquiv_symm_map_eq f (joinLeftToBridgeRightSimplex p q x)
    rw [hf, rightMappingSpaceHomEquiv_naturality]
    have hnat := simplicialJoinStdIso_naturality.{u} f (𝟙 ⦋0⦌)
    rw [CategoryTheory.Functor.map_id] at hnat
    have hnat' : (simplicialJoinStdIso m.len 0).inv ≫
        simplicialJoinBifunctor.map (SSet.stdSimplex.map f ×ₘ 𝟙 Δ[0]) =
        SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)) ≫
          (simplicialJoinStdIso n.len 0).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [reassoc_of% hnat']
  rw [hLHS, hRHS, joinLeftToBridgeRightSimplex_val]
  have hmap : SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)) ≫
      SSet.yonedaEquiv.symm (joinLeftToBridgeSimplex p q x) =
      SSet.yonedaEquiv.symm ((joinMappingBridge p q).map
        (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).op
        (joinLeftToBridgeSimplex p q x)) :=
    (yonedaEquiv_symm_map_eq (X := joinMappingBridge p q)
      (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌))
      (joinLeftToBridgeSimplex p q x)).symm
  rw [hmap, joinMappingBridge_map_eq]
  exact congrArg (SSet.yonedaEquiv (X := joinMappingBridge p q)).symm
    (joinLeftToBridgeSimplex_map p q f x)

/-- The canonical morphism `M ⟶ Hom^R_D(x, y)`. -/
def joinLeftMappingToBridgeRightMapping :
    joinLeftMapping p q ⟶
      rightMappingSpace (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) where
  app _ := ↾joinLeftToBridgeRightSimplex p q
  naturality _ _ f :=
    ConcreteCategory.hom_ext _ _ (joinLeftToBridgeRightSimplex_map p q f.unop)

private theorem bridgeRightSimplex_cut {n : SimplexCategory}
    (y : (rightMappingSpace (joinMappingBridgeLeftVertex p q)
      (joinMappingBridgeRightVertex p q)).obj (op n)) :
    (SSet.yonedaEquiv ((simplicialJoinStdIso n.len 0).inv ≫
        (rightMappingSpaceHomEquiv (SSet.stdSimplex.obj n)
          (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)
          (SSet.yonedaEquiv.symm y)).val) :
      JoinMappingBridgeSimplex p q ⦋n.len + 0 + 1⦌).cut = rightCut n := by
  let a := rightMappingSpaceHomEquiv (SSet.stdSimplex.obj n)
    (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)
    (SSet.yonedaEquiv.symm y)
  let σ : JoinMappingBridgeSimplex p q ⦋n.len + 0 + 1⦌ :=
    SSet.yonedaEquiv ((simplicialJoinStdIso n.len 0).inv ≫ a.val)
  apply rightCut_unique
  · have h2 : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' n ⦋0⦌) ≫
        SSet.yonedaEquiv.symm σ = SSet.const (joinMappingBridgeLeftVertex p q) := by
      rw [← simplicialJoinStdIso_inl, Category.assoc, Equiv.symm_apply_apply,
        Iso.hom_inv_id_assoc, a.property.1]
    have h3 := congrArg (fun g : SSet.stdSimplex.obj n ⟶ joinMappingBridge p q ↦
      (SSet.yonedaEquiv g : JoinMappingBridgeSimplex p q n).cut) h2
    have hm : SSet.yonedaEquiv (SSet.stdSimplex.map (AugmentedSimplexCategory.inl' n ⦋0⦌) ≫
        SSet.yonedaEquiv.symm σ) =
        (joinMappingBridge p q).map (AugmentedSimplexCategory.inl' n ⦋0⦌).op σ := by
      rw [← yonedaEquiv_symm_map_eq (X := joinMappingBridge p q), Equiv.apply_symm_apply]
    have hL : (SSet.yonedaEquiv (SSet.stdSimplex.map (AugmentedSimplexCategory.inl' n ⦋0⦌) ≫
        SSet.yonedaEquiv.symm σ) : (joinMappingBridge p q).obj (op n)).cut =
        AugmentedSimplexCategory.inl' n ⦋0⦌ ≫ σ.cut :=
      (congrArg (fun z : (joinMappingBridge p q).obj (op n) ↦ z.cut) hm).trans rfl
    have hR : (SSet.yonedaEquiv (SSet.const (joinMappingBridgeLeftVertex p q)) :
        (joinMappingBridge p q).obj (op n)).cut = SimplexCategory.const n ⦋1⦌ 0 := by
      ext j
      change ((SimplexCategory.const n ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom j).val = 0
      rfl
    exact hL.symm.trans (h3.trans hR)
  · have h2 : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' n ⦋0⦌) ≫
        SSet.yonedaEquiv.symm σ = SSet.const (joinMappingBridgeRightVertex p q) := by
      rw [← simplicialJoinStdIso_inr, Category.assoc, Equiv.symm_apply_apply,
        Iso.hom_inv_id_assoc, a.property.2]
    have h3 := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ joinMappingBridge p q ↦
      (SSet.yonedaEquiv g : (joinMappingBridge p q).obj (op ⦋0⦌)).cut) h2
    have hm : SSet.yonedaEquiv (SSet.stdSimplex.map (AugmentedSimplexCategory.inr' n ⦋0⦌) ≫
        SSet.yonedaEquiv.symm σ) =
        (joinMappingBridge p q).map (AugmentedSimplexCategory.inr' n ⦋0⦌).op σ := by
      rw [← yonedaEquiv_symm_map_eq (X := joinMappingBridge p q), Equiv.apply_symm_apply]
    have hL : (SSet.yonedaEquiv (SSet.stdSimplex.map (AugmentedSimplexCategory.inr' n ⦋0⦌) ≫
        SSet.yonedaEquiv.symm σ) : (joinMappingBridge p q).obj (op ⦋0⦌)).cut =
        AugmentedSimplexCategory.inr' n ⦋0⦌ ≫ σ.cut :=
      (congrArg (fun z : (joinMappingBridge p q).obj (op ⦋0⦌) ↦ z.cut) hm).trans rfl
    have hR : (SSet.yonedaEquiv (SSet.const (joinMappingBridgeRightVertex p q)) :
        JoinMappingBridgeSimplex p q ⦋0⦌).cut = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
      ext j
      fin_cases j
      rfl
    exact hL.symm.trans (h3.trans hR)

private theorem eqToHom_ext_of_eq_cut {n : SimplexCategory} {c : n ⟶ ⦋1⦌}
    {s₁ s₂ : JoinMappingBridgeSimplex p q n} (h : s₁ = s₂)
    (hc₁ : c = s₁.cut) (hc₂ : s₂.cut = c) :
    eqToHom (congrArg (cutJoinDomain K L) hc₁) ≫ s₁.ext =
      eqToHom (congrArg (cutJoinDomain K L) hc₂.symm) ≫ s₂.ext := by
  subst h; rfl

private def bridgeRightToJoinLeftSimplex {n : SimplexCategory}
    (y : (rightMappingSpace (joinMappingBridgeLeftVertex p q)
      (joinMappingBridgeRightVertex p q)).obj (op n)) :
    (joinLeftMapping p q).obj (op n) :=
  let a := rightMappingSpaceHomEquiv (SSet.stdSimplex.obj n)
    (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)
    (SSet.yonedaEquiv.symm y)
  let σ : JoinMappingBridgeSimplex p q ⦋n.len + 0 + 1⦌ :=
    SSet.yonedaEquiv ((simplicialJoinStdIso n.len 0).inv ≫ a.val)
  let hσ_cut : σ.cut = rightCut n := bridgeRightSimplex_cut p q y
  SSet.yonedaEquiv <| (joinLeftMappingHomEquiv p q (SSet.stdSimplex.obj n)).symm
    ⟨(rightCutJoinDomainIso K L n).hom ≫
        eqToHom (congrArg (cutJoinDomain K L) hσ_cut.symm) ≫ σ.ext,
      by
        have hσl : simplicialJoinInl _ _ ≫ σ.ext = fst K _ ≫ p := σ.left_eq
        rw [← Category.assoc, rightCutJoinDomainIso_inl, Category.assoc, Category.assoc,
          reassoc_of% (simplicialJoinInl_eqToHom_cutJoinDomain hσ_cut.symm), hσl,
          CartesianMonoidalCategory.whiskerLeft_fst_assoc,
          CartesianMonoidalCategory.whiskerLeft_fst_assoc]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl,
      by
        have hσr : simplicialJoinInr _ _ ≫ σ.ext = fst L _ ≫ q := σ.right_eq
        rw [← Category.assoc, rightCutJoinDomainIso_inr, Category.assoc, Category.assoc,
          reassoc_of% (simplicialJoinInr_eqToHom_cutJoinDomain hσ_cut.symm), hσr,
          CartesianMonoidalCategory.whiskerLeft_fst_assoc,
          CartesianMonoidalCategory.whiskerLeft_fst_assoc]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro l; rfl⟩

private theorem bridgeRightToJoinLeftSimplex_val {n : SimplexCategory}
    (y : (rightMappingSpace (joinMappingBridgeLeftVertex p q)
      (joinMappingBridgeRightVertex p q)).obj (op n)) :
    (joinLeftMappingHomEquiv p q (SSet.stdSimplex.obj n)
        (SSet.yonedaEquiv.symm (bridgeRightToJoinLeftSimplex p q y))).val =
      (rightCutJoinDomainIso K L n).hom ≫
        eqToHom (congrArg (cutJoinDomain K L) (bridgeRightSimplex_cut p q y).symm) ≫
          (SSet.yonedaEquiv ((simplicialJoinStdIso n.len 0).inv ≫
            (rightMappingSpaceHomEquiv (SSet.stdSimplex.obj n)
              (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)
              (SSet.yonedaEquiv.symm y)).val) :
            JoinMappingBridgeSimplex p q ⦋n.len + 0 + 1⦌).ext := by
  unfold bridgeRightToJoinLeftSimplex
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

instance isIso_joinLeftMappingToBridgeRightMapping :
    IsIso (joinLeftMappingToBridgeRightMapping p q) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨n⟩
  rw [isIso_iff_bijective]
  refine Function.bijective_iff_has_inverse.2 ⟨bridgeRightToJoinLeftSimplex p q, ?_, ?_⟩
  · intro x
    apply SSet.yonedaEquiv.symm.injective
    apply (joinLeftMappingHomEquiv p q (SSet.stdSimplex.obj n)).injective
    apply Subtype.ext
    change (joinLeftMappingHomEquiv p q (SSet.stdSimplex.obj n)
        (SSet.yonedaEquiv.symm (bridgeRightToJoinLeftSimplex p q
          (joinLeftToBridgeRightSimplex p q x)))).val = _
    rw [bridgeRightToJoinLeftSimplex_val]
    let t : JoinMappingBridgeSimplex p q ⦋n.len + 0 + 1⦌ := joinLeftToBridgeSimplex p q x
    have hσ : (SSet.yonedaEquiv ((simplicialJoinStdIso n.len 0).inv ≫
        (rightMappingSpaceHomEquiv (SSet.stdSimplex.obj n)
          (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)
          (SSet.yonedaEquiv.symm (joinLeftToBridgeRightSimplex p q x))).val) :
        JoinMappingBridgeSimplex p q ⦋n.len + 0 + 1⦌) = t := by
      rw [joinLeftToBridgeRightSimplex_val, Equiv.apply_symm_apply]
    rw [eqToHom_ext_of_eq_cut p q hσ (bridgeRightSimplex_cut p q _).symm
        (joinLeftToBridgeSimplex_cut p q x),
      eqToHom_joinLeftToBridgeSimplex_ext, Iso.hom_inv_id_assoc]
  · intro y
    apply SSet.yonedaEquiv.symm.injective
    apply (rightMappingSpaceHomEquiv (SSet.stdSimplex.obj n)
      (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)).injective
    apply Subtype.ext
    apply (cancel_epi (simplicialJoinStdIso n.len 0).inv).1
    have hL : (joinLeftMappingToBridgeRightMapping p q).app (op n)
        (bridgeRightToJoinLeftSimplex p q y) =
        joinLeftToBridgeRightSimplex p q (bridgeRightToJoinLeftSimplex p q y) := rfl
    rw [hL, joinLeftToBridgeRightSimplex_val]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    refine JoinMappingBridgeSimplex.ext_eq p q (bridgeRightSimplex_cut p q y).symm ?_
    rw [joinLeftToBridgeSimplex_ext, bridgeRightToJoinLeftSimplex_val, Iso.inv_hom_id_assoc]
    rfl

/-- Strict natural isomorphism `M = joinLeftMapping p q ≅ Hom^R_D(x, y)` (HTT Lemma 4.1.1.5,
printed p. 225). -/
def joinLeftMappingIsoBridgeRightMapping :
    joinLeftMapping p q ≅
      rightMappingSpace (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) :=
  asIso (joinLeftMappingToBridgeRightMapping p q)

private theorem rightMappingSpaceHomEquiv_eqToHom {D : SSet.{u}} {x x' y y' : D _⦋0⦌}
    (hx : x = x') (hy : y = y') {T : SSet.{u}} (g : T ⟶ rightMappingSpace x y) :
    (rightMappingSpaceHomEquiv T x' y' (g ≫ eqToHom (by rw [hx, hy]))).val =
      (rightMappingSpaceHomEquiv T x y g).val := by
  subst hx; subst hy; simp

private theorem joinLeftToBridgeSimplex_change
    (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C')
    {p' : K' ⟶ C'} {q' : L' ⟶ C'} (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q')
    {n : SimplexCategory} (x : (joinLeftMapping p q).obj (op n)) :
    joinLeftToBridgeSimplex p' q' ((joinLeftMappingChange p q a b c hp hq).app (op n) x) =
      (joinMappingBridgeMap p q a b c hp hq).app (op ⦋n.len + 0 + 1⦌)
        (joinLeftToBridgeSimplex p q x) := by
  have hprobe : (joinLeftMappingHomEquiv p' q' (SSet.stdSimplex.obj n)
      (SSet.yonedaEquiv.symm ((joinLeftMappingChange p q a b c hp hq).app (op n) x))).val =
      simplicialJoinBifunctor.map ((𝟙 (SSet.stdSimplex.obj n) ⊗ₘ a) ×ₘ b) ≫
        (joinLeftMappingHomEquiv p q (SSet.stdSimplex.obj n)
          (SSet.yonedaEquiv.symm x)).val ≫ c := by
    have hcomp : SSet.yonedaEquiv.symm ((joinLeftMappingChange p q a b c hp hq).app (op n) x) =
        SSet.yonedaEquiv.symm x ≫ joinLeftMappingChange p q a b c hp hq := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hcomp]
    exact joinLeftMappingChange_probe p q a b c hp hq (SSet.yonedaEquiv.symm x)
  have hext : (rightCutJoinDomainIso K' L' n).inv ≫
      (joinLeftMappingHomEquiv p' q' (SSet.stdSimplex.obj n)
        (SSet.yonedaEquiv.symm ((joinLeftMappingChange p q a b c hp hq).app (op n) x))).val =
      simplicialJoinBifunctor.map
        ((a ▷ (cutLeftFiber.{u} (rightCut n) : SSet.{u})) ×ₘ
          (b ▷ (cutRightFiber.{u} (rightCut n) : SSet.{u}))) ≫
        ((rightCutJoinDomainIso K L n).inv ≫
          (joinLeftMappingHomEquiv p q (SSet.stdSimplex.obj n)
            (SSet.yonedaEquiv.symm x)).val) ≫ c := by
    rw [hprobe]
    apply (cancel_epi (rightCutJoinDomainIso K' L' n).hom).1
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      ← rightCutJoinDomainIso_naturality_params]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, id_tensorHom]
  let s₁ : JoinMappingBridgeSimplex p' q' ⦋n.len + 0 + 1⦌ :=
    joinLeftToBridgeSimplex p' q' ((joinLeftMappingChange p q a b c hp hq).app (op n) x)
  let s₀ : JoinMappingBridgeSimplex p q ⦋n.len + 0 + 1⦌ := joinLeftToBridgeSimplex p q x
  let s₂ : JoinMappingBridgeSimplex p' q' ⦋n.len + 0 + 1⦌ :=
    joinMappingBridgeMapSimplex p q a b c hp hq s₀
  exact JoinMappingBridgeSimplex.ext_eq_of_cut p' q' (cut := rightCut n) (x := s₁) (y := s₂)
    rfl rfl
    (by
      have h1 := eqToHom_joinLeftToBridgeSimplex_ext p' q'
        ((joinLeftMappingChange p q a b c hp hq).app (op n) x)
      rw [← h1, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp])
    (by
      have h2 : s₂.ext = simplicialJoinBifunctor.map ((a ▷ _) ×ₘ (b ▷ _)) ≫ s₀.ext ≫ c :=
        joinMappingBridgeMapSimplex_ext p q a b c hp hq s₀
      have h0 : s₀.ext = (rightCutJoinDomainIso K L n).inv ≫
          (joinLeftMappingHomEquiv p q (SSet.stdSimplex.obj n) (SSet.yonedaEquiv.symm x)).val :=
        joinLeftToBridgeSimplex_ext p q x
      rw [h2, h0]
      exact (Category.id_comp _).symm)
    hext

private theorem joinLeftMappingToBridgeRightMapping_naturality
    (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C')
    {p' : K' ⟶ C'} {q' : L' ⟶ C'} (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q') :
    joinLeftMappingChange p q a b c hp hq ≫ joinLeftMappingToBridgeRightMapping p' q' =
      joinLeftMappingToBridgeRightMapping p q ≫
        rightMappingSpaceMap (joinMappingBridgeMap p q a b c hp hq)
          (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) ≫
        eqToHom (by rw [joinMappingBridgeMap_leftVertex, joinMappingBridgeMap_rightVertex]) := by
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.yonedaEquiv.symm.injective
  apply (rightMappingSpaceHomEquiv (SSet.stdSimplex.obj n)
    (joinMappingBridgeLeftVertex p' q') (joinMappingBridgeRightVertex p' q')).injective
  apply Subtype.ext
  apply (cancel_epi (simplicialJoinStdIso n.len 0).inv).1
  have hLHS : (simplicialJoinStdIso n.len 0).inv ≫
      (rightMappingSpaceHomEquiv _ _ _ (SSet.yonedaEquiv.symm
        ((joinLeftMappingChange p q a b c hp hq ≫
          joinLeftMappingToBridgeRightMapping p' q').app (op n) x))).val =
      SSet.yonedaEquiv.symm (joinLeftToBridgeSimplex p' q'
        ((joinLeftMappingChange p q a b c hp hq).app (op n) x)) :=
    joinLeftToBridgeRightSimplex_val p' q' ((joinLeftMappingChange p q a b c hp hq).app (op n) x)
  have hRHS : (simplicialJoinStdIso n.len 0).inv ≫
      (rightMappingSpaceHomEquiv _ _ _ (SSet.yonedaEquiv.symm
        ((joinLeftMappingToBridgeRightMapping p q ≫
          rightMappingSpaceMap (joinMappingBridgeMap p q a b c hp hq)
            (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) ≫
          eqToHom (by rw [joinMappingBridgeMap_leftVertex, joinMappingBridgeMap_rightVertex])).app (op n) x))).val =
      SSet.yonedaEquiv.symm (joinLeftToBridgeSimplex p q x) ≫
        joinMappingBridgeMap p q a b c hp hq := by
    rw [yonedaEquiv_symm_comp_app (joinLeftMappingToBridgeRightMapping p q)
        (rightMappingSpaceMap (joinMappingBridgeMap p q a b c hp hq)
            (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) ≫
          eqToHom (by rw [joinMappingBridgeMap_leftVertex, joinMappingBridgeMap_rightVertex])) x,
      ← Category.assoc,
      rightMappingSpaceHomEquiv_eqToHom (joinMappingBridgeMap_leftVertex p q a b c hp hq)
        (joinMappingBridgeMap_rightVertex p q a b c hp hq),
      rightMappingSpaceMap_homEquiv, ← Category.assoc]
    exact congrArg (· ≫ joinMappingBridgeMap p q a b c hp hq)
      (joinLeftToBridgeRightSimplex_val p q x)
  rw [hLHS, hRHS]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact joinLeftToBridgeSimplex_change p q a b c hp hq x

/-- `joinLeftMappingIsoBridgeRightMapping` is strictly natural in `(K, L, C, p, q)`. -/
theorem joinLeftMappingIsoBridgeRightMapping_naturality
    (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C')
    {p' : K' ⟶ C'} {q' : L' ⟶ C'} (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q') :
    joinLeftMappingChange p q a b c hp hq ≫ (joinLeftMappingIsoBridgeRightMapping p' q').hom =
      (joinLeftMappingIsoBridgeRightMapping p q).hom ≫
        rightMappingSpaceMap (joinMappingBridgeMap p q a b c hp hq)
          (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) ≫
        eqToHom (by rw [joinMappingBridgeMap_leftVertex, joinMappingBridgeMap_rightVertex]) := by
  simp only [joinLeftMappingIsoBridgeRightMapping, asIso_hom]
  exact joinLeftMappingToBridgeRightMapping_naturality p q a b c hp hq

end MappingSpaceIdentifications

end BridgeObject

end

end HigherToposTheory
