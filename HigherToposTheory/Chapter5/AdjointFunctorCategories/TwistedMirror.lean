module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory AugmentedSimplexCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

set_option backward.isDefEq.respectTransparency false

/- The next block identities are adapted from the pinned lean-formalizations
   TwistedArrowHorn.lean at add9228c0df77a23adcc9653d123929c556bdde1. -/
private abbrev Vertices (n : ℕ) := Fin (n + n + 2)

private def leftVertex {n : ℕ} (j : Fin (n + 1)) : Vertices n :=
  ⟨j.val, by omega⟩

private def rightVertex {n : ℕ} (j : Fin (n + 1)) : Vertices n :=
  ⟨n + n + 1 - j.val, by omega⟩

private theorem inl_apply {d : SimplexCategory} (j : Fin (d.len + 1)) :
    (inl' d d).toOrderHom j = leftVertex j :=
  Fin.ext (congrArg Fin.val (inl'_eval d d j))

private theorem inr_rev_apply {d : SimplexCategory} (j : Fin (d.len + 1)) :
    (inr' d d).toOrderHom j.rev = rightVertex j := by
  apply Fin.ext
  rw [inr'_eval]
  change d.len + 1 + j.rev.val = d.len + d.len + 1 - j.val
  have := j.isLt
  rw [Fin.val_rev]
  omega

private theorem twistedArrowOrdinal_left_apply {d e : SimplexCategory} (f : d ⟶ e)
    (j : Fin (d.len + 1)) :
    (twistedArrowOrdinal.map f).toOrderHom (leftVertex j) = leftVertex (f.toOrderHom j) := by
  have h : inl' d d ≫ twistedArrowOrdinal.map f = f ≫ inl' e e :=
    inl_comp_tensorHom (x₁ := .of d) (x₂ := .of d) (y₁ := .of e) (y₂ := .of e)
      f (SimplexCategory.rev.map f)
  have hp := congrArg (fun g ↦ g.toOrderHom j) h
  change (twistedArrowOrdinal.map f).toOrderHom ((inl' d d).toOrderHom j) =
    (inl' e e).toOrderHom (f.toOrderHom j) at hp
  simpa only [inl_apply] using hp

private theorem twistedArrowOrdinal_right_apply {d e : SimplexCategory} (f : d ⟶ e)
    (j : Fin (d.len + 1)) :
    (twistedArrowOrdinal.map f).toOrderHom (rightVertex j) = rightVertex (f.toOrderHom j) := by
  have h : inr' d d ≫ twistedArrowOrdinal.map f = SimplexCategory.rev.map f ≫ inr' e e :=
    inr_comp_tensorHom (x₁ := .of d) (x₂ := .of d) (y₁ := .of e) (y₂ := .of e)
      f (SimplexCategory.rev.map f)
  have hp := congrArg (fun g ↦ g.toOrderHom j.rev) h
  change (twistedArrowOrdinal.map f).toOrderHom ((inr' d d).toOrderHom j.rev) =
    (inr' e e).toOrderHom ((SimplexCategory.rev.map f).toOrderHom j.rev) at hp
  have hval : (SimplexCategory.rev.map f).toOrderHom j.rev = (f.toOrderHom j).rev := by
    rw [SimplexCategory.rev_map_apply, Fin.rev_rev]
    rfl
  rw [inr_rev_apply, hval, inr_rev_apply] at hp
  exact hp

private theorem left_or_right {n : ℕ} (z : Vertices n) :
    (∃ j : Fin (n + 1), leftVertex j = z) ∨ (∃ j : Fin (n + 1), rightVertex j = z) := by
  by_cases h : z.val ≤ n
  · exact Or.inl ⟨⟨z.val, Nat.lt_succ_of_le h⟩, Fin.ext rfl⟩
  · have hz := z.isLt
    refine Or.inr ⟨⟨n + n + 1 - z.val, by omega⟩, Fin.ext ?_⟩
    change n + n + 1 - (n + n + 1 - z.val) = z.val
    omega

private theorem rev_leftVertex {n : ℕ} (i : Fin (n + 1)) :
    (leftVertex i).rev = rightVertex i := by
  apply Fin.ext
  rw [Fin.val_rev]
  simp only [leftVertex, rightVertex]
  omega

private theorem rev_rightVertex {n : ℕ} (i : Fin (n + 1)) :
    (rightVertex i).rev = leftVertex i := by rw [← rev_leftVertex, Fin.rev_rev]

private theorem twistedOrdinal_rev {d e : SimplexCategory} (f : d ⟶ e) :
    SimplexCategory.rev.map (twistedArrowOrdinal.map f) = twistedArrowOrdinal.map f := by
  ext j
  suffices h : (SimplexCategory.rev.map (twistedArrowOrdinal.map f)).toOrderHom j =
    (twistedArrowOrdinal.map f).toOrderHom j from congrArg Fin.val h
  rcases left_or_right j with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · calc
      _ = ((twistedArrowOrdinal.map f).toOrderHom (rightVertex i)).rev := by
        exact congrArg (fun x ↦ ((twistedArrowOrdinal.map f).toOrderHom x).rev)
          (rev_leftVertex i)
      _ = (rightVertex (f.toOrderHom i)).rev := congrArg Fin.rev
        (twistedArrowOrdinal_right_apply f i)
      _ = leftVertex (f.toOrderHom i) := rev_rightVertex _
      _ = _ := (twistedArrowOrdinal_left_apply f i).symm
  · calc
      _ = ((twistedArrowOrdinal.map f).toOrderHom (leftVertex i)).rev := by
        exact congrArg (fun x ↦ ((twistedArrowOrdinal.map f).toOrderHom x).rev)
          (rev_rightVertex i)
      _ = (leftVertex (f.toOrderHom i)).rev := congrArg Fin.rev
        (twistedArrowOrdinal_left_apply f i)
      _ = rightVertex (f.toOrderHom i) := rev_leftVertex _
      _ = _ := (twistedArrowOrdinal_right_apply f i).symm

private def reflectSimplex {n : ℕ} {d : SimplexCategory} (a : (Δ[n] : SSet.{u}).obj (op d)) :
    (Δ[n] : SSet.{u}).obj (op d) :=
  stdSimplex.objEquiv.symm (SimplexCategory.rev.map (stdSimplex.objEquiv a))

private theorem reflectSimplex_app {n : ℕ} {d : SimplexCategory}
    (a : (Δ[n] : SSet.{u}).obj (op d)) (i : Fin (d.len + 1)) :
    (stdSimplex.objEquiv (reflectSimplex a)).toOrderHom i =
      ((stdSimplex.objEquiv a).toOrderHom i.rev).rev := rfl

private theorem reflectSimplex_naturality {n : ℕ} {d e : SimplexCategory} (f : e ⟶ d)
    (a : (Δ[n] : SSet.{u}).obj (op (twistedArrowOrdinal.obj d))) :
    reflectSimplex ((Δ[n] : SSet.{u}).map (twistedArrowOrdinal.map f).op a) =
      (Δ[n] : SSet.{u}).map (twistedArrowOrdinal.map f).op (reflectSimplex a) := by
  apply stdSimplex.objEquiv.injective
  change SimplexCategory.rev.map (twistedArrowOrdinal.map f ≫ stdSimplex.objEquiv a) =
    twistedArrowOrdinal.map f ≫ SimplexCategory.rev.map (stdSimplex.objEquiv a)
  rw [SimplexCategory.rev.map_comp, twistedOrdinal_rev]
  rfl

/-- Reflect nested intervals by sending [i,j] to [n-j,n-i]. -/
def twistedMirror (n : ℕ) : T (Δ[n] : SSet.{u}) ⟶ T (Δ[n] : SSet.{u}) where
  app d := TypeCat.ofHom fun a ↦ SSet.opObjEquiv.symm (reflectSimplex (SSet.opObjEquiv a))
  naturality := by
    rintro ⟨d⟩ ⟨e⟩ f
    apply ConcreteCategory.hom_ext
    intro a
    apply SSet.opObjEquiv.injective
    change reflectSimplex ((Δ[n] : SSet.{u}).map
      (twistedArrowOrdinal.map (SimplexCategory.rev.map f.unop)).op (SSet.opObjEquiv a)) =
      (Δ[n] : SSet.{u}).map (twistedArrowOrdinal.map (SimplexCategory.rev.map f.unop)).op
        (reflectSimplex (SSet.opObjEquiv a))
    exact reflectSimplex_naturality (SimplexCategory.rev.map f.unop) (SSet.opObjEquiv a)

private theorem reflectSimplex_boundary {n : ℕ} {d : SimplexCategory}
    {a : (Δ[n] : SSet.{u}).obj (op d)}
    (ha : a ∈ (boundary n).obj (op d)) : reflectSimplex a ∈ (boundary n).obj (op d) := by
  obtain ⟨i, hi⟩ := (mem_boundary_iff_notMem_range a).1 ha
  refine (mem_boundary_iff_notMem_range _).2 ⟨i.rev, ?_⟩
  rintro ⟨j, hj⟩

  change (stdSimplex.objEquiv (reflectSimplex a)).toOrderHom j = i.rev at hj
  rw [reflectSimplex_app] at hj
  exact hi ⟨j.rev, Fin.rev_injective hj⟩

def twistedMirrorBoundary (n : ℕ) :
    T (boundary.{u} n).toSSet ⟶ T (boundary.{u} n).toSSet where
  app d := TypeCat.ofHom fun a ↦ SSet.opObjEquiv.symm
    ⟨reflectSimplex (SSet.opObjEquiv a).val, reflectSimplex_boundary (SSet.opObjEquiv a).property⟩
  naturality := by
    rintro ⟨d⟩ ⟨e⟩ f
    apply ConcreteCategory.hom_ext
    intro a
    apply SSet.opObjEquiv.injective
    apply Subtype.ext
    change reflectSimplex ((Δ[n] : SSet.{u}).map
      (twistedArrowOrdinal.map (SimplexCategory.rev.map f.unop)).op (SSet.opObjEquiv a).val) =
      (Δ[n] : SSet.{u}).map (twistedArrowOrdinal.map (SimplexCategory.rev.map f.unop)).op
        (reflectSimplex (SSet.opObjEquiv a).val)
    exact reflectSimplex_naturality (SimplexCategory.rev.map f.unop) (SSet.opObjEquiv a).val

@[reassoc]
theorem twistedMirrorBoundary_ι (n : ℕ) :
    twistedMirrorBoundary.{u} n ≫ Tmap (boundary n).ι =
      Tmap (boundary n).ι ≫ twistedMirror n := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  rfl

@[reassoc]
theorem twistedMirror_src (n : ℕ) :
    twistedMirror.{u} n ≫ src Δ[n] = tgt Δ[n] ≫ (stdSimplex.opIso ⦋n⦌).inv := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro a
  apply SSet.opObjEquiv.injective
  apply stdSimplex.ext
  intro i
  change (stdSimplex.objEquiv (reflectSimplex (SSet.opObjEquiv a))).toOrderHom
      ((inl' ⦋d⦌ ⦋d⦌).toOrderHom i) =
    ((stdSimplex.objEquiv (SSet.opObjEquiv a)).toOrderHom ((inr' ⦋d⦌ ⦋d⦌).toOrderHom i.rev)).rev
  rw [inl_apply, reflectSimplex_app, rev_leftVertex, inr_rev_apply]

end HigherToposTheory.AdjointFunctorCategories
