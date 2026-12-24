module

public import HigherToposTheory.Chapter2.CoherentNerveEdge
import LeanFormalizations.Quasicategories.MarkedEnrichedFunctor

/-!
# Subcategories of simplicial categories and their coherent nerves

A `SimplicialSubcategory` of a simplicial category `C` is a class of objects and a class of arrows
which contains the identities, is closed under composition, and is a union of components of the Hom
complexes. It gives a simplicial category `toSimplicialCategory`, whose Hom complexes consist of the
simplices all of whose vertices are arrows of the class.

The inclusion induces a monomorphism of coherent nerves. Its image consists of the simplices whose
vertices are objects of the class and whose edges are arrows of the class. So the subcategories of
∞-categories of [HTT §1.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=62) which come
from a simplicial category are again coherent nerves.
-/

@[expose] public section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- A class of objects and arrows of a simplicial category `C` which contains the identities, is
closed under composition, and contains with an arrow every arrow which it maps to by an edge. -/
structure SimplicialSubcategory (C : SmallSimplicialCategory.{u}) where
  /-- The objects of the subcategory. -/
  objs : C → Prop
  /-- The arrows of the subcategory. -/
  arrows (x y : C) : (x ⟶[SSet.{u}] y) _⦋0⦌ → Prop
  id_mem (x : C) : objs x → arrows x x (SSet.unitHomEquiv _ (eId SSet.{u} x))
  comp_mem {x y z : C} (f : (x ⟶[SSet.{u}] y) _⦋0⦌) (g : (y ⟶[SSet.{u}] z) _⦋0⦌) :
    arrows x y f → arrows y z g → arrows x z ((eComp SSet.{u} x y z).app (op ⦋0⦌) (f, g))
  of_edge {x y : C} {f g : (x ⟶[SSet.{u}] y) _⦋0⦌} : Edge f g → arrows x y f → arrows x y g

namespace SimplicialSubcategory

variable {C : SmallSimplicialCategory.{u}} (S : SimplicialSubcategory C)

/-- The simplices of the Hom from `x` to `y` all of whose vertices are arrows of `S`. -/
def hom (x y : C) : (x ⟶[SSet.{u}] y).Subcomplex where
  obj n := {s | ∀ i : ⦋0⦌ ⟶ n.unop, S.arrows x y ((x ⟶[SSet.{u}] y).map i.op s)}
  map {n m} α s hs i := by
    have h := hs (i ≫ α.unop)
    rwa [op_comp, Functor.map_comp_apply] at h

theorem mem_hom_iff {x y : C} {n : SimplexCategoryᵒᵖ} (s : (x ⟶[SSet.{u}] y).obj n) :
    s ∈ (S.hom x y).obj n ↔ ∀ i : ⦋0⦌ ⟶ n.unop, S.arrows x y ((x ⟶[SSet.{u}] y).map i.op s) :=
  Iff.rfl

theorem mem_hom_vertex_iff {x y : C} (s : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    s ∈ (S.hom x y).obj (op ⦋0⦌) ↔ S.arrows x y s := by
  rw [mem_hom_iff]
  have h (i : ⦋0⦌ ⟶ ⦋0⦌) : (x ⟶[SSet.{u}] y).map i.op s = s := by
    rw [Subsingleton.elim i (𝟙 _), op_id, Functor.map_id_apply]
  exact ⟨fun H ↦ h (𝟙 _) ▸ H (𝟙 _), fun H i ↦ (h i).symm ▸ H⟩

/-- The objects of the subcategory. -/
abbrev Obj := {x : C // S.objs x}

theorem range_eId_le (x : S.Obj) :
    Subcomplex.range (eId SSet.{u} x.val) ≤ S.hom x.val x.val := by
  rintro n _ ⟨a, rfl⟩ i
  rw [← NatTrans.naturality_apply]
  exact S.id_mem x.val x.property

theorem range_eComp_le (x y z : C) :
    Subcomplex.range (((S.hom x y).ι ⊗ₘ (S.hom y z).ι) ≫ eComp SSet.{u} x y z) ≤ S.hom x z := by
  rintro n _ ⟨⟨a, b⟩, rfl⟩ i
  let t : ((x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z) : SSet.{u}).obj n := (a.val, b.val)
  have h := ConcreteCategory.congr_hom ((eComp SSet.{u} x y z).naturality i.op) t
  exact (congrArg (S.arrows x z) h).mp (S.comp_mem _ _ (a.property i) (b.property i))

/-- The composition of the subcategory. -/
def comp (x y z : C) : (S.hom x y : SSet.{u}) ⊗ (S.hom y z : SSet.{u}) ⟶ (S.hom x z : SSet.{u}) :=
  Subcomplex.lift (((S.hom x y).ι ⊗ₘ (S.hom y z).ι) ≫ eComp SSet.{u} x y z) (S.range_eComp_le x y z)

@[reassoc]
theorem comp_ι (x y z : C) : S.comp x y z ≫ (S.hom x z).ι =
    ((S.hom x y).ι ⊗ₘ (S.hom y z).ι) ≫ eComp SSet.{u} x y z :=
  Subcomplex.lift_ι _ _

instance : EnrichedCategory SSet.{u} S.Obj where
  Hom x y := (S.hom x.val y.val : SSet.{u})
  id x := Subcomplex.lift (eId SSet.{u} x.val) (S.range_eId_le x)
  comp x y z := S.comp x.val y.val z.val
  id_comp x y := by
    ext n s
    have h := ConcreteCategory.congr_hom (congr_app (e_id_comp SSet.{u} x.val y.val) n) s.val
    exact Subtype.ext h
  comp_id x y := by
    ext n s
    have h := ConcreteCategory.congr_hom (congr_app (e_comp_id SSet.{u} x.val y.val) n) s.val
    exact Subtype.ext h
  assoc w x y z := by
    ext n s
    let t : ((w.val ⟶[SSet.{u}] x.val) ⊗ (x.val ⟶[SSet.{u}] y.val) ⊗
      (y.val ⟶[SSet.{u}] z.val) : SSet.{u}).obj n := (s.1.val, s.2.1.val, s.2.2.val)
    have h := ConcreteCategory.congr_hom
      (congr_app (e_assoc SSet.{u} w.val x.val y.val z.val) n) t
    exact Subtype.ext h

/-- The subcategory as a simplicial category. -/
def toSimplicialCategory : SmallSimplicialCategory.{u} := EnrichedCat.of SSet.{u} S.Obj

/-- The inclusion of the subcategory. -/
def inclusion : S.toSimplicialCategory ⟶ C where
  obj x := x.val
  map x y := (S.hom x.val y.val).ι
  map_id x := Subcomplex.lift_ι (eId SSet.{u} x.val) (S.range_eId_le x)
  map_comp x y z := S.comp_ι x.val y.val z.val

theorem mono_inclusion : Mono S.inclusion where
  right_cancellation {T} g k h := by
    have hobj (x : T) : g.obj x = k.obj x :=
      Subtype.ext (congrArg (fun F : T ⟶ C ↦ F.obj x) h)
    obtain ⟨go, gm, _, _⟩ := g
    obtain ⟨ko, km, _, _⟩ := k
    obtain rfl : go = ko := funext hobj
    congr
    funext x y
    apply (cancel_mono (S.hom (go x).val (go y).val).ι).1
    injection h with _ h₂
    exact congrFun (congrFun h₂ x) y

theorem mono_nerve_inclusion : Mono (simplicialNerveFunctor.map S.inclusion) := by
  have := S.mono_inclusion
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro a b h
  exact (cancel_mono S.inclusion).1 h

/-- A simplicial functor to `C` which takes values in the subcategory. -/
theorem exists_factor {A : SmallSimplicialCategory.{u}} (F : A ⟶ C) (h₀ : ∀ x, S.objs (F.obj x))
    (h₁ : ∀ x y, Subcomplex.range (F.map x y) ≤ S.hom (F.obj x) (F.obj y)) :
    ∃ G : A ⟶ S.toSimplicialCategory, G ≫ S.inclusion = F := by
  let G : A ⟶ S.toSimplicialCategory :=
    { obj := fun x ↦ ⟨F.obj x, h₀ x⟩
      map := fun x y ↦ Subcomplex.lift (F.map x y) (h₁ x y)
      map_id := fun x ↦ by
        apply (cancel_mono (S.hom (F.obj x) (F.obj x)).ι).1
        exact (Category.assoc _ _ _).trans ((congrArg _ (Subcomplex.lift_ι _ _)).trans
          ((F.map_id x).trans (Subcomplex.lift_ι (eId SSet.{u} (F.obj x))
            (S.range_eId_le ⟨F.obj x, h₀ x⟩)).symm))
      map_comp := fun x y z ↦ by
        apply (cancel_mono (S.hom (F.obj x) (F.obj z)).ι).1
        refine (Category.assoc _ _ _).trans ((congrArg _ (Subcomplex.lift_ι _ _)).trans ?_)
        refine (F.map_comp x y z).trans ?_
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine Eq.trans ?_ (congrArg _ (S.comp_ι _ _ _)).symm
        refine Eq.trans ?_ (Category.assoc _ _ _)
        refine congrArg (· ≫ eComp SSet.{u} (F.obj x) (F.obj y) (F.obj z)) ?_
        refine Eq.trans ?_ (tensorHom_comp_tensorHom _ _ _ _).symm
        exact congrArg₂ (· ⊗ₘ ·) (Subcomplex.lift_ι _ (h₁ x y)).symm
          (Subcomplex.lift_ι _ (h₁ y z)).symm }
  refine ⟨G, EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_⟩
  exact (Category.comp_id _).trans (Subcomplex.lift_ι _ (h₁ x y))

/-- The arrow of `C` underlying an edge of its coherent nerve lies in `S`. -/
def IsArrow (e : (simplicialNerveFunctor.obj C) _⦋1⦌) : Prop :=
  S.arrows (EnrichedFunctor.obj e coherentIntervalSource)
    (EnrichedFunctor.obj e coherentIntervalTarget)
    ((EnrichedFunctor.map e coherentIntervalSource coherentIntervalTarget).app (op ⦋0⦌)
      (nerveEquiv.symm (thickeningEndpointPath (ULift.up 0) (ULift.up 1) (by decide))))

theorem isArrow_iff {x y : C} (f : CoherentNerveEdge x y) :
    S.IsArrow (SSet.yonedaEquiv f.val) ↔ S.arrows x y (coherentNerveEdgeEquiv x y f) := by
  obtain ⟨f, hx, hy⟩ := f
  obtain rfl := (coherentNerveEdge_source f).symm.trans hx
  obtain rfl := (coherentNerveEdge_target f).symm.trans hy
  rw [coherentNerveEdgeEquiv_apply]
  refine iff_of_eq (congrArg (S.arrows _ _) ?_)
  have hs : Subsingleton ((coherentIntervalSource.{u} ⟶[SSet.{u}] coherentIntervalTarget) _⦋0⦌) :=
    ((coherentIntervalPathIso.{u}.app (op ⦋0⦌)).toEquiv.symm).injective.subsingleton (β := PUnit)
  have hv : (nerveEquiv.symm (thickeningEndpointPath (ULift.up.{u} (0 : Fin 2)) (ULift.up 1)
      (by decide)) : (coherentIntervalSource.{u} ⟶[SSet.{u}] coherentIntervalTarget) _⦋0⦌) =
        SSet.unitHomEquiv _ coherentIntervalPathIso.hom := hs.elim _ _
  refine (congrArg _ hv).trans ?_
  exact (congrArg (fun g ↦ SSet.unitHomEquiv _ (coherentIntervalPathIso.hom ≫ g))
    (Category.comp_id (EnrichedFunctor.map (SSet.yonedaEquiv f) _ _))).symm

/-- **Simplices of the nerve of a subcategory.** -/
theorem mem_range_nerve_inclusion_iff {n : ℕ} (σ : (simplicialNerveFunctor.obj C) _⦋n⦌) :
    σ ∈ (Subcomplex.range (simplicialNerveFunctor.map S.inclusion)).obj (op ⦋n⦌) ↔
      (∀ i, S.objs (EnrichedFunctor.obj σ i)) ∧
      ∀ α : ⦋1⦌ ⟶ ⦋n⦌, S.IsArrow ((simplicialNerveFunctor.obj C).map α.op σ) := by
  constructor
  · rintro ⟨τ, rfl⟩
    refine ⟨fun i ↦ (EnrichedFunctor.obj τ i).property, fun α ↦ ?_⟩
    rw [← NatTrans.naturality_apply]
    let ρ := (simplicialNerveFunctor.obj S.toSimplicialCategory).map α.op τ
    exact (S.mem_hom_vertex_iff _).1 ((EnrichedFunctor.map ρ coherentIntervalSource
      coherentIntervalTarget).app (op ⦋0⦌) (nerveEquiv.symm _)).property
  · rintro ⟨h₀, h₁⟩
    obtain ⟨G, hG⟩ := S.exists_factor (A := cosimplicialThickening.obj ⦋n⦌) σ h₀ fun i j ↦ by
      rintro m _ ⟨p, rfl⟩ k
      rw [← NatTrans.naturality_apply]
      let q : SimplicialThickening.Path i.as j.as := nerveEquiv
        (show nerve (SimplicialThickening.Path i.as j.as) _⦋0⦌ from
          (nerve (SimplicialThickening.Path i.as j.as)).map k.op p)
      have hij : i.as ≤ j.as := q.le
      let α : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkOfLe i.as.down j.as.down hij
      let r := thickeningEndpointPath i.as j.as hij
      have hr : r ⟶ q := ⟨⟨⟨by
        rintro _ (rfl | rfl)
        exacts [q.left, q.right]⟩⟩⟩
      have hv := thickeningFunctor_endpointVertex α.toOrderHom.uliftMap (ULift.up.{u} 0)
        (ULift.up 1)
        (by decide)
      have h : S.arrows (EnrichedFunctor.obj σ i) (EnrichedFunctor.obj σ j)
          ((EnrichedFunctor.map σ i j).app (op ⦋0⦌)
            ((nerveEquiv (C := SimplicialThickening.Path i.as j.as)).symm r)) :=
        (congrArg (fun v ↦ S.arrows (EnrichedFunctor.obj σ i) (EnrichedFunctor.obj σ j)
          ((EnrichedFunctor.map σ i j).app (op ⦋0⦌) v)) hv).mp (h₁ α)
      have hq := S.of_edge ((nerve.edgeMk hr).map (EnrichedFunctor.map σ i j)) h
      exact (congrArg (fun v ↦ S.arrows (EnrichedFunctor.obj σ i) (EnrichedFunctor.obj σ j)
          ((EnrichedFunctor.map σ i j).app (op ⦋0⦌) v)) 
          ((nerveEquiv (C := SimplicialThickening.Path i.as j.as)).symm_apply_apply _)).mp hq
    exact ⟨G, hG⟩

end SimplicialSubcategory

end

end HigherToposTheory
