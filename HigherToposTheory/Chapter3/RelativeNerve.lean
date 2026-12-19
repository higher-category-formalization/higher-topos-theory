module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter2.InitialFinalObjects
import LeanFormalizations.Quasicategories.CofinalSmoothBaseChange
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Relative nerves

The relative nerve of a strict simplicial-set diagram on an ordinary category,
as in [HTT Definition 3.2.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=213).
We store the maps from the initial segments of the ordinal. The data for a
nonempty subset is the restriction from the initial segment ending at its
maximum.
-/

@[expose] public section

open CategoryTheory Opposite Limits SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace RelativeNerve

/-- The inclusion of an initial segment of a finite ordinal. -/
def prefixInclusion {j k : ℕ} (h : j ≤ k) : ⦋j⦌ ⟶ ⦋k⦌ :=
  SimplexCategory.mkHom
    { toFun := Fin.castLE (Nat.succ_le_succ h)
      monotone' := fun _ _ h ↦ h }

/-- Restrict an ordinal map to the initial segment ending at a specified index. -/
def prefixRestriction {d e : SimplexCategory} (a : d ⟶ e) (j : Fin (d.len + 1)) :
    ⦋j.val⦌ ⟶ ⦋(a.toOrderHom j).val⦌ :=
  SimplexCategory.mkHom
    { toFun k := ⟨(a.toOrderHom (k.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)))).val, by
        apply Nat.lt_succ_of_le
        apply a.toOrderHom.monotone
        exact Nat.le_of_lt_succ k.isLt⟩
      monotone' := fun _ _ h ↦ a.toOrderHom.monotone h }

private theorem prefixInclusion_id (j : ℕ) : prefixInclusion (le_refl j) = 𝟙 ⦋j⦌ := by
  ext k : 3
  rfl

private theorem prefixRestriction_id (d : SimplexCategory) (j : Fin (d.len + 1)) :
    prefixRestriction (𝟙 d) j = 𝟙 ⦋j.val⦌ := by
  ext k : 3
  rfl

private theorem prefixRestriction_comp {d e r : SimplexCategory}
    (a : d ⟶ e) (b : e ⟶ r) (j : Fin (d.len + 1)) :
    prefixRestriction (a ≫ b) j =
      prefixRestriction a j ≫ prefixRestriction b (a.toOrderHom j) := by
  ext k : 3
  rfl

private theorem prefixRestriction_naturality {d e : SimplexCategory} (a : d ⟶ e)
    {i j : Fin (d.len + 1)} (h : i ≤ j) :
    prefixInclusion (show i.val ≤ j.val from h) ≫ prefixRestriction a j =
      prefixRestriction a i ≫
        prefixInclusion (show (a.toOrderHom i).val ≤ (a.toOrderHom j).val from a.toOrderHom.monotone h) := by
  ext k : 3
  rfl

variable {C : Type u} [SmallCategory C]

/-- A simplex over a chain `σ` in the indexing category has a compatible
map from each initial segment into the value at the end of that segment. -/
structure Simplex (F : C ⥤ SSet.{u}) (n : ℕ) where
  base : ComposableArrows C n
  value (j : Fin (n + 1)) : (Δ[j.val] : SSet.{u}) ⟶ F.obj (base.obj j)
  compatible {i j : Fin (n + 1)} (h : i ≤ j) :
    SSet.stdSimplex.map (prefixInclusion (show i.val ≤ j.val from h)) ≫ value j =
      value i ≫ F.map (base.map (homOfLE h))

variable {F : C ⥤ SSet.{u}}

private theorem Simplex.ext_value {n : ℕ} {x y : Simplex F n} (h : x.base = y.base)
    (hv : ∀ j, HEq (x.value j) (y.value j)) : x = y := by
  cases x
  cases y
  cases h
  congr
  exact funext fun j ↦ eq_of_heq (hv j)

/-- Restrict the base chain and each map in the tuple along the induced
map of initial segments. -/
def Simplex.restrict {d e : SimplexCategory} (a : d ⟶ e) (x : Simplex F e.len) :
    Simplex F d.len where
  base := (nerve C).map a.op x.base
  value j := SSet.stdSimplex.map (prefixRestriction a j) ≫ x.value (a.toOrderHom j)
  compatible {i j} h := by
    change _ ≫ (SSet.stdSimplex.map (prefixRestriction a j) ≫ x.value (a.toOrderHom j)) =
      (SSet.stdSimplex.map (prefixRestriction a i) ≫ x.value (a.toOrderHom i)) ≫
        F.map (x.base.map (homOfLE (a.toOrderHom.monotone h)))
    erw [← Category.assoc, ← Functor.map_comp, prefixRestriction_naturality a h,
      Functor.map_comp, Category.assoc, x.compatible (a.toOrderHom.monotone h), Category.assoc]

/-- Restriction along the identity leaves the relative simplex unchanged. -/
theorem Simplex.restrict_id (d : SimplexCategory) (x : Simplex F d.len) :
    x.restrict (𝟙 d) = x := by
  refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
  change SSet.stdSimplex.map (prefixRestriction (𝟙 d) j) ≫ x.value j = x.value j
  rw [prefixRestriction_id]
  exact (congrArg (· ≫ x.value j) (SSet.stdSimplex.{u}.map_id ⦋j.val⦌)).trans (Category.id_comp _)

/-- Restriction along a composite is successive restriction. -/
theorem Simplex.restrict_comp {d e r : SimplexCategory} (a : d ⟶ e) (b : e ⟶ r)
    (x : Simplex F r.len) : x.restrict (a ≫ b) = (x.restrict b).restrict a := by
  refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
  change SSet.stdSimplex.map (prefixRestriction (a ≫ b) j) ≫
    x.value (b.toOrderHom (a.toOrderHom j)) =
      SSet.stdSimplex.map (prefixRestriction a j) ≫
        SSet.stdSimplex.map (prefixRestriction b (a.toOrderHom j)) ≫
          x.value (b.toOrderHom (a.toOrderHom j))
  rw [prefixRestriction_comp]
  exact (congrArg (· ≫ x.value (b.toOrderHom (a.toOrderHom j)))
    (SSet.stdSimplex.{u}.map_comp (prefixRestriction a j) (prefixRestriction b (a.toOrderHom j)))).trans
      (Category.assoc _ _ _)

end RelativeNerve

open RelativeNerve

variable {C : Type u} [SmallCategory C]

/-- The unmarked relative nerve of a covariant simplicial-set diagram on an
ordinary category. -/
def relativeNerve (F : C ⥤ SSet.{u}) : SSet.{u} where
  obj d := Simplex F d.unop.len
  map a := ↾fun x ↦ x.restrict a.unop
  map_id d := ConcreteCategory.hom_ext _ _ fun x ↦ Simplex.restrict_id d.unop x
  map_comp a b := ConcreteCategory.hom_ext _ _ fun x ↦ Simplex.restrict_comp b.unop a.unop x

/-- The projection of the relative nerve forgets the tuple of initial-segment maps. -/
def relativeNerveProjection (F : C ⥤ SSet.{u}) : relativeNerve F ⟶ nerve C where
  app _ := ↾fun x ↦ x.base
  naturality _ _ _ := rfl

/-- A natural transformation acts on every initial-segment value and keeps
the indexing simplex unchanged. -/
def relativeNerveMap {F G : C ⥤ SSet.{u}} (η : F ⟶ G) : relativeNerve F ⟶ relativeNerve G where
  app d := ↾fun x ↦
    { base := x.base
      value j := x.value j ≫ η.app (x.base.obj j)
      compatible {i j} h := by
        rw [← Category.assoc, x.compatible h, Category.assoc, η.naturality, ← Category.assoc] }
  naturality {d e} a := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Simplex.ext_value rfl fun j ↦ ?_
    change HEq ((SSet.stdSimplex.map (prefixRestriction a.unop j) ≫ x.value (a.unop.toOrderHom j)) ≫
      η.app (x.base.obj (a.unop.toOrderHom j)))
      (SSet.stdSimplex.map (prefixRestriction a.unop j) ≫
        (x.value (a.unop.toOrderHom j) ≫ η.app (x.base.obj (a.unop.toOrderHom j))))
    exact heq_of_eq (Category.assoc _ _ _)

@[reassoc (attr := simp)]
theorem relativeNerveMap_projection {F G : C ⥤ SSet.{u}} (η : F ⟶ G) :
    relativeNerveMap η ≫ relativeNerveProjection G = relativeNerveProjection F :=
  rfl

@[simp]
theorem relativeNerveMap_id (F : C ⥤ SSet.{u}) : relativeNerveMap (𝟙 F) = 𝟙 (relativeNerve F) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
  exact Category.comp_id _

@[reassoc, simp]
theorem relativeNerveMap_comp {F G H : C ⥤ SSet.{u}} (η : F ⟶ G) (θ : G ⟶ H) :
    relativeNerveMap (η ≫ θ) = relativeNerveMap η ≫ relativeNerveMap θ := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
  exact (Category.assoc _ _ _).symm

/-- The relative nerve is functorial over the fixed ordinary nerve. -/
def relativeNerveFunctor : (C ⥤ SSet.{u}) ⥤ Over (nerve C) where
  obj F := Over.mk (relativeNerveProjection F)
  map η := Over.homMk (relativeNerveMap η) (relativeNerveMap_projection η)
  map_id F := Over.OverMorphism.ext (relativeNerveMap_id F)
  map_comp η θ := Over.OverMorphism.ext (relativeNerveMap_comp η θ)

namespace RelativeNerve

private theorem prefixInclusion_comp {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    prefixInclusion h ≫ prefixInclusion h' = prefixInclusion (h.trans h') := by
  ext j₀ : 3
  rfl

private theorem prefixRestriction_comp_inclusion {d e : SimplexCategory}
    (a : d ⟶ e) (j : Fin (d.len + 1)) :
    prefixRestriction a j ≫ prefixInclusion ((a.toOrderHom j).isLt |> Nat.le_of_lt_succ) =
      prefixInclusion (j.isLt |> Nat.le_of_lt_succ) ≫ a := by
  ext i : 3
  rfl

/-- The relative simplex determined by a simplex in a single diagram value. -/
def constantBaseSimplex (F : C ⥤ SSet.{u}) (a : C) (d : SimplexCategory)
    (v : (F.obj a).obj (op d)) : Simplex F d.len where
  base := (Functor.const _).obj a
  value j := SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫ SSet.yonedaEquiv.symm v
  compatible {i j} h := by
    change _ ≫ _ = _ ≫ F.map (𝟙 a)
    rw [F.map_id, Category.comp_id, ← Category.assoc, ← Functor.map_comp, prefixInclusion_comp]

end RelativeNerve

/-- A diagram value includes into the relative nerve over the corresponding
constant simplex of the indexing nerve. -/
def relativeNerveFiberInclusion (F : C ⥤ SSet.{u}) (a : C) : F.obj a ⟶ relativeNerve F where
  app d := ↾constantBaseSimplex F a d.unop
  naturality {d e} g := by
    apply ConcreteCategory.hom_ext
    intro v
    change constantBaseSimplex F a e.unop ((F.obj a).map g v) =
      (constantBaseSimplex F a d.unop v).restrict g.unop
    refine Simplex.ext_value rfl fun j ↦ ?_
    change HEq
      (SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
        SSet.yonedaEquiv.symm ((F.obj a).map g v))
      (SSet.stdSimplex.map (prefixRestriction g.unop j) ≫
        SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ (g.unop.toOrderHom j).isLt)) ≫
          SSet.yonedaEquiv.symm v)
    have h : SSet.yonedaEquiv.symm ((F.obj a).map g v) =
        SSet.stdSimplex.map g.unop ≫ SSet.yonedaEquiv.symm v := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      rfl
    rw [h]
    apply heq_of_eq
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      prefixRestriction_comp_inclusion]

namespace RelativeNerve

private theorem lastValue_constantBaseSimplex (F : C ⥤ SSet.{u}) (a : C) (d : SimplexCategory)
    (v : (F.obj a).obj (op d)) :
    (constantBaseSimplex F a d v).value (Fin.last d.len) = SSet.yonedaEquiv.symm v := by
  change SSet.stdSimplex.map (prefixInclusion (le_refl d.len)) ≫ SSet.yonedaEquiv.symm v = _
  rw [prefixInclusion_id]
  erw [SSet.stdSimplex.map_id, Category.id_comp]

private theorem constantBaseSimplex_unique (F : C ⥤ SSet.{u}) (a : C) (d : SimplexCategory)
    (s : Simplex F d.len) (hs : s.base = (Functor.const _).obj a) :
    s = constantBaseSimplex F a d (SSet.yonedaEquiv
      (s.value (Fin.last d.len) ≫ F.map (eqToHom (congrArg (fun t : ComposableArrows C d.len ↦
        t.obj (Fin.last d.len)) hs)))) := by
  obtain ⟨σ, val, hc⟩ := s
  change σ = (Functor.const _).obj a at hs
  subst σ
  refine Simplex.ext_value rfl fun j ↦ ?_
  apply heq_of_eq
  change val j = SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
    SSet.yonedaEquiv.symm (SSet.yonedaEquiv (val (Fin.last d.len) ≫ F.map (𝟙 a)))
  erw [Equiv.symm_apply_apply, F.map_id, Category.comp_id]
  have h := hc (Fin.le_last j)
  change _ = _ ≫ F.map (𝟙 a) at h
  simpa only [F.map_id, Category.comp_id] using h.symm

end RelativeNerve

/-- The relative nerve's value inclusion exhibits the actual strict fiber over
that object of the indexing category. -/
theorem isPullback_relativeNerveFiber (F : C ⥤ SSet.{u}) (a : C) :
    IsPullback (relativeNerveFiberInclusion F a) (SSet.stdSimplex.isTerminalObj₀.from (F.obj a))
      (relativeNerveProjection F) (SSet.const (nerveEquiv.symm a)) := by
  apply IsPullback.of_forall_isPullback_app
  intro d
  apply (Types.isPullback_iff _ _ _ _).2
  refine ⟨?_, ?_, ?_⟩
  · exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  · intro x y ⟨h, _⟩
    change constantBaseSimplex F a d.unop x = constantBaseSimplex F a d.unop y at h
    apply SSet.yonedaEquiv.symm.injective
    have hv (s t : Simplex F d.unop.len) (e : s = t) : HEq (s.value (Fin.last d.unop.len))
        (t.value (Fin.last d.unop.len)) := by subst t; rfl
    exact (lastValue_constantBaseSimplex F a d.unop x).symm.trans
      ((eq_of_heq (hv (constantBaseSimplex F a d.unop x) (constantBaseSimplex F a d.unop y) h)).trans
        (lastValue_constantBaseSimplex F a d.unop y))
  · intro x y h
    change x.base = (Functor.const _).obj a at h
    let v := SSet.yonedaEquiv (x.value (Fin.last d.unop.len) ≫ F.map (eqToHom
      (congrArg (fun t : ComposableArrows C d.unop.len ↦ t.obj (Fin.last d.unop.len)) h)))
    refine ⟨v, (constantBaseSimplex_unique F a d.unop x h).symm, ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The strict fiber of the relative nerve at an object is isomorphic to the
original simplicial set at that object. -/
def relativeNerveFiberIso (F : C ⥤ SSet.{u}) (a : C) :
    pullback (relativeNerveProjection F) (SSet.const (nerveEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ _) ≅ F.obj a :=
  (isPullback_relativeNerveFiber F a).isoPullback.symm

/-- Base change along an ordinary functor postcomposes the indexing chain and
keeps the initial-segment values. -/
def relativeNerveReindex {D : Type u} [SmallCategory D] (Q : D ⥤ C)
    (F : C ⥤ SSet.{u}) : relativeNerve (Q ⋙ F) ⟶ relativeNerve F where
  app _ := ↾fun x ↦ ⟨x.base ⋙ Q, x.value, x.compatible⟩

/-- Relative nerves take ordinary reindexing to the actual simplicial pullback. -/
theorem isPullback_relativeNerveReindex {D : Type u} [SmallCategory D] (Q : D ⥤ C)
    (F : C ⥤ SSet.{u}) :
    IsPullback (relativeNerveReindex Q F) (relativeNerveProjection (Q ⋙ F))
      (relativeNerveProjection F) (nerveMap Q) := by
  apply IsPullback.of_forall_isPullback_app
  intro d
  apply (Types.isPullback_iff _ _ _ _).2
  refine ⟨rfl, ?_, ?_⟩
  · intro x y ⟨h, hb⟩
    refine Simplex.ext_value hb fun j ↦ ?_
    have hv (s t : Simplex F d.unop.len) (e : s = t) : HEq (s.value j) (t.value j) := by
      subst t
      rfl
    exact hv _ _ h
  · intro x σ h
    obtain ⟨τ, val, hc⟩ := x
    change τ = σ ⋙ Q at h
    subst τ
    exact ⟨⟨σ, val, hc⟩, rfl, rfl⟩

namespace RelativeNerve

private theorem prefixRestriction_last {d e : SimplexCategory} (g : d ⟶ e) :
    prefixRestriction g (Fin.last d.len) ≫
        prefixInclusion (Nat.le_of_lt_succ (g.toOrderHom (Fin.last d.len)).isLt) = g := by
  have h := prefixRestriction_comp_inclusion g (Fin.last d.len)
  change _ = prefixInclusion (le_refl d.len) ≫ g at h
  rw [prefixInclusion_id, Category.id_comp] at h
  exact h

variable {F : C ⥤ SSet.{u}}

/-- Evaluate an ordinal simplex at its last segment, with postcomposition to
the value at a terminal object of the indexing category. -/
def Simplex.terminalValue {t : C} (ht : IsTerminal t) {d : SimplexCategory}
    (x : Simplex F d.len) : (Δ[d.len] : SSet.{u}) ⟶ F.obj t :=
  x.value (Fin.last d.len) ≫ F.map (ht.from _)

private theorem Simplex.value_heq {n : ℕ} {x y : Simplex F n}
    (h : x = y) (i : Fin (n + 1)) : HEq (x.value i) (y.value i) := by
  subst y
  rfl

/-- The value of a nonempty face is the initial-segment datum at its
last vertex restricted along the given ordinal map. -/
def Simplex.faceValue {m n : ℕ} (x : Simplex F n) (a : ⦋m⦌ ⟶ ⦋n⦌) :
    (Δ[m] : SSet.{u}) ⟶ F.obj ((x.restrict a).base.obj (Fin.last m)) :=
  (x.restrict a).value (Fin.last m)

/-- The values of all nonempty faces satisfy the relative nerve compatibility
under further restriction, including when its last vertex moves earlier. -/
theorem Simplex.faceValue_compatible {k m n : ℕ} (x : Simplex F n)
    (a : ⦋m⦌ ⟶ ⦋n⦌) (b : ⦋k⦌ ⟶ ⦋m⦌) :
    SSet.stdSimplex.map b ≫ x.faceValue a =
      x.faceValue (b ≫ a) ≫
        F.map ((x.restrict a).base.map (homOfLE (Fin.le_last (b.toOrderHom (Fin.last k))))) := by
  let y := x.restrict a
  have hv : (x.restrict (b ≫ a)).value (Fin.last k) = (y.restrict b).value (Fin.last k) :=
    eq_of_heq (Simplex.value_heq (x.restrict_comp b a) (Fin.last k))
  calc
    _ = (y.restrict b).value (Fin.last k) ≫
        F.map (y.base.map (homOfLE (Fin.le_last (b.toOrderHom (Fin.last k))))) := by
      change SSet.stdSimplex.map b ≫ y.value (Fin.last m) =
        (SSet.stdSimplex.map (prefixRestriction b (Fin.last k)) ≫
          y.value (b.toOrderHom (Fin.last k))) ≫ F.map (y.base.map (homOfLE (Fin.le_last _)))
      rw [Category.assoc, ← y.compatible (Fin.le_last (b.toOrderHom (Fin.last k))),
        ← Category.assoc, ← SSet.stdSimplex.map_comp, prefixRestriction_last]
    _ = _ := congrArg (· ≫ _) hv.symm

private theorem Simplex.terminalValue_restrict {t : C} (ht : IsTerminal t)
    {d e : SimplexCategory} (g : d ⟶ e) (x : Simplex F e.len) :
    (x.restrict g).terminalValue ht = SSet.stdSimplex.map g ≫ x.terminalValue ht := by
  let j := g.toOrderHom (Fin.last d.len)
  let h : j ≤ Fin.last e.len := Fin.le_last j
  have hh : ht.from (x.base.obj j) = x.base.map (homOfLE h) ≫ ht.from (x.base.obj (Fin.last e.len)) :=
    ht.hom_ext _ _
  change (SSet.stdSimplex.map (prefixRestriction g (Fin.last d.len)) ≫ x.value j) ≫
      F.map (ht.from (x.base.obj j)) = SSet.stdSimplex.map g ≫
    x.value (Fin.last e.len) ≫ F.map (ht.from (x.base.obj (Fin.last e.len)))
  rw [hh, F.map_comp]
  let k := F.map (ht.from (x.base.obj (Fin.last e.len)))
  have hc := congrArg (fun (l : (Δ[j.val] : SSet.{u}) ⟶ F.obj (x.base.obj (Fin.last e.len))) ↦
    l ≫ k) (x.compatible h)
  rw [Category.assoc, Category.assoc] at hc
  rw [Category.assoc, ← hc, ← Category.assoc, ← SSet.stdSimplex.map_comp, prefixRestriction_last]

/-- Evaluation into the diagram value at a terminal indexing object. The map
uses the terminal arrow out of the last vertex of every coherent simplex. -/
def terminalEvaluation (F : C ⥤ SSet.{u}) {t : C} (ht : IsTerminal t) :
    relativeNerve F ⟶ F.obj t where
  app _ := ↾fun x ↦ SSet.yonedaEquiv (x.terminalValue ht)
  naturality {d e} g := by
    apply ConcreteCategory.hom_ext
    intro x
    change SSet.yonedaEquiv ((x.restrict g.unop).terminalValue ht) =
      (F.obj t).map g (SSet.yonedaEquiv (x.terminalValue ht))
    exact (congrArg SSet.yonedaEquiv
      (Simplex.terminalValue_restrict ht g.unop (x : Simplex F d.unop.len))).trans
        (SSet.yonedaEquiv_naturality g.unop (x.terminalValue ht)).symm

end RelativeNerve

namespace RelativeNerve

variable {F : C ⥤ SSet.{u}}

private abbrev previousFace (n : ℕ) : ⦋n⦌ ⟶ ⦋n+1⦌ :=
  prefixInclusion (Nat.le_succ n)

private theorem previousFace_eq_δ (n : ℕ) : previousFace n = SimplexCategory.δ (Fin.last (n + 1)) := by
  ext j : 3
  change (j.castSucc : Fin (n + 2)) = (Fin.last (n + 1)).succAbove j
  rw [Fin.succAbove_last]

private theorem prefixRestriction_previousFace {n : ℕ} (j : Fin (n + 1)) :
    prefixRestriction (previousFace n) j = 𝟙 ⦋j.val⦌ := by
  ext k : 3
  rfl

private theorem Simplex.previousFace_value {n : ℕ} (x : Simplex F (n + 1)) (j : Fin (n + 1)) :
    (x.restrict (previousFace n)).value j = x.value j.castSucc := by
  change SSet.stdSimplex.map (prefixRestriction (previousFace n) j) ≫ x.value j.castSucc =
    x.value j.castSucc
  rw [prefixRestriction_previousFace]
  exact (congrArg (· ≫ x.value j.castSucc) (SSet.stdSimplex.{u}.map_id ⦋j.val⦌)).trans
    (Category.id_comp _)

private theorem Simplex.ext_previousFace {n : ℕ} {x y : Simplex F (n + 1)}
    (hb : x.base = y.base) (h : x.restrict (previousFace n) = y.restrict (previousFace n))
    (ht : HEq (x.value (Fin.last (n + 1))) (y.value (Fin.last (n + 1)))) : x = y := by
  refine Simplex.ext_value hb fun j ↦ ?_
  induction j using Fin.lastCases with
  | last => exact ht
  | cast j =>
    rw [← x.previousFace_value j, ← y.previousFace_value j]
    exact Simplex.value_heq h j

private def Simplex.append {n : ℕ} (s : ComposableArrows C (n + 1)) (x : Simplex F n)
    (hx : x.base = (nerve C).map (previousFace n).op s)
    (z : (Δ[n+1] : SSet.{u}) ⟶ F.obj (s.obj (Fin.last (n + 1))))
    (hz : SSet.stdSimplex.map (previousFace n) ≫ z =
      x.value (Fin.last n) ≫ F.map
        (eqToHom (congrArg (fun t : ComposableArrows C n ↦ t.obj (Fin.last n)) hx) ≫
          s.map (homOfLE (Fin.le_last ((Fin.last n).castSucc))))) :
    Simplex F (n + 1) := by
  obtain ⟨b, v, h⟩ := x
  change b = _ at hx
  subst b
  let data : ∀ j : Fin (n + 2), (Δ[j.val] : SSet.{u}) ⟶ F.obj (s.obj j) :=
    Fin.lastCases z v
  refine ⟨s, data, ?_⟩
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
    have hEq : j = Fin.last (n + 1) := le_antisymm (Fin.le_last _) hij
    subst j
    dsimp only [data]
    erw [Fin.lastCases_last]
    change SSet.stdSimplex.map (prefixInclusion (le_refl (n + 1))) ≫ z =
      z ≫ F.map (s.map (homOfLE le_rfl))
    rw [prefixInclusion_id]
    erw [SSet.stdSimplex.map_id, Category.id_comp,
      Subsingleton.elim (homOfLE le_rfl) (𝟙 _), s.map_id, F.map_id, Category.comp_id]
  | cast i =>
    induction j using Fin.lastCases with
    | cast j =>
      dsimp only [data]
      erw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact h (Fin.castSucc_le_castSucc_iff.mp hij)
    | last =>
      let k := Fin.last n
      have hz' : SSet.stdSimplex.map (previousFace n) ≫ z =
          v k ≫ F.map (s.map (homOfLE (Fin.le_last k.castSucc))) := by
        change SSet.stdSimplex.map (previousFace n) ≫ z =
          v k ≫ F.map (𝟙 (s.obj k.castSucc) ≫ s.map (homOfLE (Fin.le_last k.castSucc))) at hz
        erw [Category.id_comp] at hz
        exact hz
      dsimp only [data]
      erw [Fin.lastCases_last, Fin.lastCases_castSucc]
      change SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ i.isLt |>.trans (Nat.le_succ n))) ≫ z =
        v i ≫ F.map (s.map (homOfLE hij))
      rw [← prefixInclusion_comp (Nat.le_of_lt_succ i.isLt) (Nat.le_succ n),
        SSet.stdSimplex.map_comp, Category.assoc, hz', ← Category.assoc, h (Fin.le_last i), Category.assoc]
      let hh : i.castSucc ≤ k.castSucc := Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)
      change v i ≫ F.map (s.map (homOfLE hh)) ≫ F.map (s.map (homOfLE (Fin.le_last k.castSucc))) =
        v i ≫ F.map (s.map (homOfLE hij))
      erw [← F.map_comp, ← s.map_comp]
      rfl

private theorem Simplex.append_previousFace {n : ℕ} (s : ComposableArrows C (n + 1)) (x : Simplex F n)
    (hx : x.base = (nerve C).map (previousFace n).op s) (z) (hz) :
    (x.append s hx z hz).restrict (previousFace n) = x := by
  obtain ⟨b, v, h⟩ := x
  change b = _ at hx
  subst b
  refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
  rw [Simplex.previousFace_value]
  dsimp only [Simplex.append, id_eq]
  erw [Fin.lastCases_castSucc]

private theorem Simplex.append_lastValue {n : ℕ} (s : ComposableArrows C (n + 1)) (x : Simplex F n)
    (hx : x.base = (nerve C).map (previousFace n).op s) (z) (hz) :
    HEq ((x.append s hx z hz).value (Fin.last (n + 1))) z := by
  obtain ⟨b, v, h⟩ := x
  change b = _ at hx
  subst b
  dsimp only [Simplex.append, id_eq]
  erw [Fin.lastCases_last]

private theorem Simplex.append_base {n : ℕ} (s : ComposableArrows C (n + 1)) (x : Simplex F n)
    (hx : x.base = (nerve C).map (previousFace n).op s) (z) (hz) :
    (x.append s hx z hz).base = s := by
  obtain ⟨b, v, h⟩ := x
  change b = _ at hx
  subst b
  rfl

private theorem Simplex.append_terminalValue {t : C} (ht : IsTerminal t) {n : ℕ}
    (s : ComposableArrows C (n + 1)) (x : Simplex F n)
    (hx : x.base = (nerve C).map (previousFace n).op s) (z) (hz)
    (hs : s.obj (Fin.last (n + 1)) = t) :
    (x.append s hx z hz).terminalValue ht = z ≫ F.map (eqToHom hs) := by
  obtain ⟨b, v, h⟩ := x
  change b = _ at hx
  subst b
  dsimp only [Simplex.terminalValue, Simplex.append, id_eq]
  erw [Fin.lastCases_last]
  rw [ht.hom_ext (ht.from (s.obj (Fin.last (n + 1)))) (eqToHom hs)]

private theorem Simplex.lastValue_heq_of_terminalValue {t : C} (ht : IsTerminal t)
    {d : SimplexCategory} {x y : Simplex F d.len} (hb : x.base = y.base)
    (hl : x.base.obj (Fin.last d.len) = t)
    (h : x.terminalValue ht = y.terminalValue ht) :
    HEq (x.value (Fin.last d.len)) (y.value (Fin.last d.len)) := by
  obtain ⟨b, v, hc⟩ := x
  obtain ⟨b', v', hc'⟩ := y
  change b = b' at hb
  subst b'
  apply heq_of_eq
  change v (Fin.last d.len) = v' (Fin.last d.len)
  apply (cancel_mono (F.map (eqToHom hl))).1
  change v (Fin.last d.len) ≫ F.map (ht.from _) = v' (Fin.last d.len) ≫ F.map (ht.from _) at h
  rwa [ht.hom_ext (ht.from _) (eqToHom hl)] at h

private theorem terminalEvaluation_comp {t : C} (ht : IsTerminal t) {d : SimplexCategory}
    (x : SSet.stdSimplex.obj d ⟶ relativeNerve F) :
    x ≫ terminalEvaluation F ht = (SSet.yonedaEquiv x).terminalValue ht :=
  SSet.yonedaEquiv.injective (SSet.yonedaEquiv_comp x (terminalEvaluation F ht))

private theorem projection_comp {d : SimplexCategory}
    (x : SSet.stdSimplex.obj d ⟶ relativeNerve F) :
    SSet.yonedaEquiv (x ≫ relativeNerveProjection F) = (SSet.yonedaEquiv x).base :=
  SSet.yonedaEquiv_comp x (relativeNerveProjection F)

private theorem δ_preserves_last {n : ℕ} (j : Fin (n + 2)) (hj : j ≠ Fin.last (n + 1)) :
    (SimplexCategory.δ j).toOrderHom (Fin.last n) = Fin.last (n + 1) := by
  change j.succAbove (Fin.last n) = _
  rw [Fin.succAbove_of_lt_succ _ _ (Fin.succ_last _ ▸ Fin.lt_last_iff_ne_last.2 hj), Fin.succ_last]

private theorem lastFace_intersection {n : ℕ} {i : Fin (n + 3)} (hi : i < Fin.last (n + 2))
    (j : Fin (n + 3)) (hj : j ≠ i) (hjlast : j ≠ Fin.last (n + 2)) :
    SSet.stdSimplex.{u}.map (previousFace n) ≫ SSet.horn.ι i j hj =
      SSet.stdSimplex.δ (j.castPred hjlast) ≫ SSet.horn.ι i (Fin.last (n + 2)) hi.ne' := by
  apply (cancel_mono (SSet.horn.{u} (n + 2) i).ι).1
  rw [Category.assoc, Category.assoc, SSet.horn.ι_ι, SSet.horn.ι_ι,
    previousFace_eq_δ]
  change SSet.stdSimplex.map (SimplexCategory.δ (Fin.last (n + 1))) ≫ SSet.stdSimplex.map (SimplexCategory.δ j) =
    SSet.stdSimplex.map (SimplexCategory.δ (j.castPred hjlast)) ≫
      SSet.stdSimplex.map (SimplexCategory.δ (Fin.last (n + 2)))
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  exact (SimplexCategory.δ_comp_δ (Fin.le_last (j.castPred hjlast))).symm

private theorem hasLift_leftHorn_terminal {n : ℕ} {i : Fin (n + 2)} (hi : i < Fin.last (n + 1))
    {t : C} (ht : IsTerminal t) [KanComplex (F.obj t)]
    {b : (Δ[n+1] : SSet.{u}) ⟶ nerve C}
    (hLast : (SSet.yonedaEquiv b).obj (Fin.last (n + 1)) = t)
    {a : (Λ[n+1, i] : SSet.{u}) ⟶ relativeNerve F}
    (sq : CommSq a Λ[n+1, i].ι (relativeNerveProjection F) b) : sq.HasLift := by
  let f := SSet.horn.ι i (Fin.last (n + 1)) hi.ne'
  let s := SSet.yonedaEquiv b
  let x := SSet.yonedaEquiv (f ≫ a)
  have hf : f ≫ Λ[n+1, i].ι = SSet.stdSimplex.map (previousFace n) := by
    rw [SSet.horn.ι_ι, previousFace_eq_δ]
    rfl
  have hx : x.base = (nerve C).map (previousFace n).op s := by
    rw [← projection_comp, Category.assoc, sq.w, ← Category.assoc, hf, ← SSet.yonedaEquiv_naturality]
  obtain ⟨v, hv⟩ := KanComplex.hornFilling (a ≫ terminalEvaluation F ht)
  let z := v ≫ F.map (eqToHom hLast.symm)
  have hz : SSet.stdSimplex.map (previousFace n) ≫ z =
      x.value (Fin.last n) ≫ F.map (eqToHom (congrArg (fun r : ComposableArrows C n ↦ r.obj (Fin.last n)) hx) ≫
        s.map (homOfLE (Fin.le_last ((Fin.last n).castSucc)))) := by
    have hff : SSet.stdSimplex.map (previousFace n) ≫ v = x.terminalValue ht := by
      rw [← hf, Category.assoc, ← hv, ← Category.assoc, terminalEvaluation_comp]
    change _ ≫ (v ≫ _) = _
    rw [← Category.assoc, hff]
    dsimp only [Simplex.terminalValue]
    rw [Category.assoc, ← Functor.map_comp]
    congr 2
    apply (cancel_mono (eqToHom hLast)).1
    exact ht.hom_ext _ _
  let y := x.append s hx z hz
  let l := (SSet.yonedaEquiv (X := relativeNerve F) (n := ⦋n + 1⦌)).symm y
  have hLy : SSet.yonedaEquiv l = y := Equiv.apply_symm_apply _ _
  have hlBase : l ≫ relativeNerveProjection F = b := by
    apply SSet.yonedaEquiv.injective
    rw [projection_comp]
    exact (congrArg (fun t : Simplex F (n + 1) ↦ t.base) hLy).trans (Simplex.append_base s x hx z hz)
  have hlLast : SSet.stdSimplex.map (previousFace n) ≫ l = f ≫ a := by
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_naturality (previousFace n) l).symm.trans
      ((congrArg (Simplex.restrict (previousFace n)) hLy).trans (Simplex.append_previousFace s x hx z hz))
  have hlEval : l ≫ terminalEvaluation F ht = v := by
    calc
      _ = y.terminalValue ht := (terminalEvaluation_comp ht l).trans (congrArg (Simplex.terminalValue ht) hLy)
      _ = z ≫ F.map (eqToHom hLast) := Simplex.append_terminalValue ht s x hx z hz hLast
      _ = v := by
        dsimp only [z]
        rw [Category.assoc, ← F.map_comp, eqToHom_trans, eqToHom_refl, F.map_id, Category.comp_id]
  refine CommSq.HasLift.mk' ⟨l, ?_, hlBase⟩
  apply SSet.horn.hom_ext
  intro j hj
  let g := SSet.horn.ι i j hj
  have hd : SSet.stdSimplex.{u}.map (SimplexCategory.δ j) = SSet.stdSimplex.δ j := rfl
  have hι : g ≫ Λ[n+1, i].ι = SSet.stdSimplex.map (SimplexCategory.δ j) :=
    (SSet.horn.ι_ι i j hj).trans hd.symm
  -- Compare the restrictions to the individual faces as maps out of a standard simplex.
  have he : SSet.stdSimplex.map (SimplexCategory.δ j) ≫ l = g ≫ a := by
    by_cases hjLast : j = Fin.last (n + 1)
    · subst j
      exact (congrArg (fun g ↦ SSet.stdSimplex.map g ≫ l) (previousFace_eq_δ n).symm).trans hlLast
    · let c := SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ j) ≫ l)
      let c' := SSet.yonedaEquiv (g ≫ a)
      have hb : c.base = c'.base := by
        rw [show c.base = SSet.yonedaEquiv ((SSet.stdSimplex.map (SimplexCategory.δ j) ≫ l) ≫
          relativeNerveProjection F) from (projection_comp _).symm,
          show c'.base = SSet.yonedaEquiv ((g ≫ a) ≫ relativeNerveProjection F) from
            (projection_comp _).symm, Category.assoc, Category.assoc, hlBase, sq.w, ← Category.assoc g,
          SSet.horn.ι_ι, hd]
      have hlast : c.base.obj (Fin.last n) = t := by
        rw [show c.base = SSet.yonedaEquiv ((SSet.stdSimplex.map (SimplexCategory.δ j) ≫ l) ≫
          relativeNerveProjection F) from (projection_comp _).symm, Category.assoc, hlBase,
          ← SSet.yonedaEquiv_naturality]
        change s.obj ((SimplexCategory.δ j).toOrderHom (Fin.last n)) = t
        rw [δ_preserves_last j hjLast, hLast]
      have hc : c.terminalValue ht = c'.terminalValue ht := by
        rw [← terminalEvaluation_comp, ← terminalEvaluation_comp, Category.assoc, hlEval]
        calc
          _ = (g ≫ Λ[n+1, i].ι) ≫ v := congrArg (· ≫ v) hι.symm
          _ = g ≫ (a ≫ terminalEvaluation F ht) := by rw [Category.assoc, ← hv]
          _ = _ := (Category.assoc _ _ _).symm
      have hv' := Simplex.lastValue_heq_of_terminalValue ht hb hlast hc
      apply SSet.yonedaEquiv.injective
      change c = c'
      cases n with
      | zero =>
        refine Simplex.ext_value hb fun k ↦ ?_
        have : k = Fin.last 0 := Fin.eq_zero k
        subst k
        exact hv'
      | succ n =>
        refine Simplex.ext_previousFace hb ?_ hv'
        have hc₁ : c.restrict (previousFace n) = SSet.yonedaEquiv
            (SSet.stdSimplex.map (previousFace n) ≫ (SSet.stdSimplex.map (SimplexCategory.δ j) ≫ l)) :=
          SSet.yonedaEquiv_naturality (previousFace n) (SSet.stdSimplex.map (SimplexCategory.δ j) ≫ l)
        have hc₂ : c'.restrict (previousFace n) = SSet.yonedaEquiv
            (SSet.stdSimplex.map (previousFace n) ≫ (g ≫ a)) :=
          SSet.yonedaEquiv_naturality (previousFace n) (g ≫ a)
        refine hc₁.trans ((congrArg SSet.yonedaEquiv ?_).trans hc₂.symm)
        let w := SSet.stdSimplex.δ (j.castPred hjLast)
        let p := SSet.stdSimplex.map (previousFace n)
        have hInter : p ≫ g = w ≫ f := lastFace_intersection hi j hj hjLast
        calc
          p ≫ (SSet.stdSimplex.map (SimplexCategory.δ j) ≫ l) =
              (p ≫ g) ≫ (Λ[n+2, i].ι ≫ l) := by
                rw [← hι]
                simp only [Category.assoc]
          _ = (w ≫ f) ≫ (Λ[n+2, i].ι ≫ l) := congrArg (· ≫ (Λ[n+2, i].ι ≫ l)) hInter
          _ = w ≫ (SSet.stdSimplex.map (previousFace (n + 1)) ≫ l) := by
            rw [Category.assoc, ← Category.assoc f, hf]
          _ = w ≫ (f ≫ a) := congrArg (w ≫ ·) hlLast
          _ = p ≫ (g ≫ a) := by rw [← Category.assoc, ← hInter, Category.assoc]
  change (Λ[n+1, i].ι ≫ l).app (op ⦋n⦌) (SSet.horn.face i j hj) =
    a.app (op ⦋n⦌) (SSet.horn.face i j hj)
  have hp := congrArg SSet.yonedaEquiv he
  have h' : SSet.yonedaEquiv (g ≫ (Λ[n+1, i].ι ≫ l)) = SSet.yonedaEquiv (g ≫ a) := by
    rw [← Category.assoc, SSet.horn.ι_ι]
    exact hp
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.horn.yonedaEquiv_ι] at h'
  exact h'

private def liftOrdinalChain {n : ℕ} (b : (Δ[n] : SSet.{u}) ⟶ nerve C) :
    ULift.{u} (Fin (n + 1)) ⥤ C :=
  (show Monotone (ULift.down : ULift.{u} (Fin (n + 1)) → Fin (n + 1))
    from fun _ _ h ↦ h).functor ⋙ SSet.yonedaEquiv b

private theorem liftOrdinalChain_nerve {n : ℕ} (b : (Δ[n] : SSet.{u}) ⟶ nerve C) :
    (stdSimplex.isoNerve n).hom ≫ nerveMap (liftOrdinalChain b) = b := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  rfl

private theorem hasLift_leftHorn_of_kan {n : ℕ} {i : Fin (n + 2)} (hi : i < Fin.last (n + 1))
    (hF : ∀ c, (F.obj c).KanComplex)
    {a : (Λ[n+1, i] : SSet.{u}) ⟶ relativeNerve F}
    {b : (Δ[n+1] : SSet.{u}) ⟶ nerve C}
    (sq : CommSq a Λ[n+1, i].ι (relativeNerveProjection F) b) : sq.HasLift := by
  let Q := liftOrdinalChain b
  let e := (stdSimplex.isoNerve.{u} (n + 1)).hom
  let P := isPullback_relativeNerveReindex Q F
  let z := Λ[n+1, i].ι ≫ e
  have h : a ≫ relativeNerveProjection F = z ≫ nerveMap Q := by
    rw [sq.w, Category.assoc, liftOrdinalChain_nerve b]
  let a' := P.lift a z h
  have sq' : CommSq a' Λ[n+1, i].ι (relativeNerveProjection (Q ⋙ F)) e :=
    ⟨P.lift_snd _ _ _⟩
  let t : ULift.{u} (Fin (n + 2)) := ⟨Fin.last (n + 1)⟩
  let ht : IsTerminal t :=
    IsTerminal.ofUniqueHom (fun c ↦ homOfLE (Fin.le_last c.down)) (fun _ _ ↦ Subsingleton.elim _ _)
  let : ((Q ⋙ F).obj t).KanComplex := hF (Q.obj t)
  have hLast : (SSet.yonedaEquiv e).obj (Fin.last (n + 1)) = t := rfl
  obtain ⟨hL⟩ := (hasLift_leftHorn_terminal hi ht hLast sq').exists_lift
  refine CommSq.HasLift.mk' ⟨hL.l ≫ relativeNerveReindex Q F, ?_, ?_⟩
  · rw [← Category.assoc, hL.fac_left, P.lift_fst]
  · rw [Category.assoc, P.w, ← Category.assoc, hL.fac_right, liftOrdinalChain_nerve b]

end RelativeNerve

/-- For a pointwise Kan diagram, the actual relative nerve projection is a left fibration. -/
theorem leftFibrations_relativeNerveProjection (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).KanComplex) : leftFibrations (relativeNerveProjection F) := by
  rintro _ _ _ @⟨n, i, hi⟩
  exact ⟨fun sq ↦ hasLift_leftHorn_of_kan hi hF sq⟩


/-- Evaluation at a terminal indexing object retracts its strict fiber
inclusion, by the identities at that object. -/
@[reassoc (attr := simp)]
theorem relativeNerveFiberInclusion_terminalEvaluation (F : C ⥤ SSet.{u})
    {t : C} (ht : IsTerminal t) :
    relativeNerveFiberInclusion F t ≫ terminalEvaluation F ht = 𝟙 (F.obj t) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro v
  change SSet.yonedaEquiv ((constantBaseSimplex F t d.unop v).terminalValue ht) = v
  have hh : (constantBaseSimplex F t d.unop v).terminalValue ht = SSet.yonedaEquiv.symm v := by
    unfold Simplex.terminalValue
    erw [lastValue_constantBaseSimplex, ht.hom_ext (ht.from t) (𝟙 t), F.map_id, Category.comp_id]
  rw [hh, Equiv.apply_symm_apply]

/-- For Kan values, the strict fiber at a terminal object includes cofinally
into the relative nerve. -/
theorem isCofinal_relativeNerveFiberInclusion_of_isTerminal (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).KanComplex) {t : C} (ht : IsTerminal t) :
    IsCofinal (relativeNerveFiberInclusion F t) := by
  have hv : IsFinal (nerve C) (nerveEquiv.symm t) :=
    (isFinal_nerve_iff_nonempty_isTerminal t).2 ⟨ht⟩
  exact (isCofinal_iff_isRightCofinal _).2
    ((isRightCofinal_of_rightAnodyne hv.rightAnodyneExtensions_point).of_isPullback_leftFibration
      (isPullback_relativeNerveFiber F t).flip (leftFibrations_relativeNerveProjection F hF))

/-- Evaluation at a terminal object is a geometric weak equivalence for a
pointwise Kan diagram. -/
theorem simplicialGeometricWeakEquivalences_relativeNerve_terminalEvaluation (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).KanComplex) {t : C} (ht : IsTerminal t) :
    simplicialGeometricWeakEquivalences (terminalEvaluation F ht) := by
  let L := toKanHomotopyCategory.{u}
  let : IsIso (L.map (relativeNerveFiberInclusion F t)) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_isCofinal
        (isCofinal_relativeNerveFiberInclusion_of_isTerminal F hF ht))
  have : IsIso (L.map (relativeNerveFiberInclusion F t) ≫ L.map (terminalEvaluation F ht)) := by
    rw [← L.map_comp, relativeNerveFiberInclusion_terminalEvaluation]
    infer_instance
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    (IsIso.of_isIso_comp_left (L.map (relativeNerveFiberInclusion F t)) _)

end

end HigherToposTheory
