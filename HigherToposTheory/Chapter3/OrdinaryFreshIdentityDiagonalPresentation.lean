module

public import HigherToposTheory.Chapter3.OrdinaryFreshIdentityPresentation
public import HigherToposTheory.Chapter3.MarkedFreshNerveRealization
import all HigherToposTheory.Chapter3.OrdinaryFreshIdentityPresentation
import all HigherToposTheory.Chapter3.OrdinaryFreshIdentityChains
import all HigherToposTheory.Chapter3.MarkedFreshNerveRealization
import all HigherToposTheory.Chapter3.MarkedPresheafBarDiagonal

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.FreshIdentity

open MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (X : SimplicialObject Cat.{u, u})

/-- View the vertically simplicial diagram of fresh nerves along its
two original simplicial indices. -/
def diagonalNerve : SSet.{u} := markedBarDiagonalFunctor.obj (freshNerves.obj X)

/-- A horizontal chain and a standard simplex coordinate give a
simplex of the fresh diagonal. -/
def diagonalChart {m n : ℕ} (s : ⦋m⦌ ⟶ ⦋n⦌) (a : ComposableArrows (X.obj (op ⦋m⦌)) n) :
    (diagonalNerve X).obj (op ⦋m⦌) :=
  (nerve (FreshIdentity (X.obj (op ⦋m⦌)))).map s.op (oldChain a)

theorem diagonalChart_face {m n j : ℕ} (s : ⦋m⦌ ⟶ ⦋n⦌) (f : ⦋n⦌ ⟶ ⦋j⦌) [Mono f]
    (a : ComposableArrows (X.obj (op ⦋m⦌)) j) :
    diagonalChart X (s ≫ f) a = diagonalChart X s ((SimplexCategory.toCat.map f).toFunctor ⋙ a) := by
  let N := nerve (FreshIdentity (X.obj (op ⦋m⦌)))
  unfold diagonalChart
  change N.map (s ≫ f).op (oldChain a) = N.map s.op (oldChain ((SimplexCategory.toCat.map f).toFunctor ⋙ a))
  rw [op_comp, N.map_comp, oldChain_map_injective a f ((SimplexCategory.mono_iff_injective (f := f)).1 inferInstance)]
  rfl

theorem diagonalChart_map {l m n : ℕ} (k : op ⦋m⦌ ⟶ op ⦋l⦌)
    (s : ⦋m⦌ ⟶ ⦋n⦌) (a : ComposableArrows (X.obj (op ⦋m⦌)) n) :
    (diagonalNerve X).map k (diagonalChart X s a) =
      diagonalChart X (k.unop ≫ s) (a ⋙ (X.map k).toFunctor) := by
  let t := (SimplexCategory.toCat.map s).toFunctor
  let v := (SimplexCategory.toCat.map k.unop).toFunctor
  let T := (X.map k).toFunctor
  let j := mapFunctor T
  change v ⋙ ((t ⋙ oldChain a) ⋙ j) =
    (SimplexCategory.toCat.map (k.unop ≫ s)).toFunctor ⋙ oldChain (a ⋙ T)
  rw [oldChain_comp, Functor.map_comp]
  rfl

/-- Every simplex of the fresh diagonal belongs to one of the genuine
fat charts. -/
theorem exists_diagonalChart {m : ℕ} (b : (diagonalNerve X).obj (op ⦋m⦌)) :
    ∃ (n : ℕ) (s : ⦋m⦌ ⟶ ⦋n⦌) (a : ComposableArrows (X.obj (op ⦋m⦌)) n),
      b = diagonalChart X s a := by
  let F := chartFactorization (C := X.obj (op ⦋m⦌)) b
  exact ⟨F.degree, F.opMap, F.chain, F.fac⟩

variable {Y : SSet.{u}}
  (cell : ∀ {m n : ℕ}, (⦋m⦌ ⟶ ⦋n⦌) → ComposableArrows (X.obj (op ⦋m⦌)) n → Y.obj (op ⦋m⦌))
  (face : ∀ {m n j : ℕ} (s : ⦋m⦌ ⟶ ⦋n⦌) (f : ⦋n⦌ ⟶ ⦋j⦌) [Mono f]
    (a : ComposableArrows (X.obj (op ⦋m⦌)) j),
    cell (s ≫ f) a = cell s ((SimplexCategory.toCat.map f).toFunctor ⋙ a))
  (vertical : ∀ {l m n : ℕ} (k : op ⦋m⦌ ⟶ op ⦋l⦌)
    (s : ⦋m⦌ ⟶ ⦋n⦌) (a : ComposableArrows (X.obj (op ⦋m⦌)) n),
    Y.map k (cell s a) = cell (k.unop ≫ s) (a ⋙ (X.map k).toFunctor))

private def diagonalDescAt {m : ℕ} (b : (diagonalNerve X).obj (op ⦋m⦌)) : Y.obj (op ⦋m⦌) :=
  let F := chartFactorization (C := X.obj (op ⦋m⦌)) b
  cell F.opMap F.chain

private theorem diagonalDescAt_of_epi {m n : ℕ} (s : ⦋m⦌ ⟶ ⦋n⦌) [Epi s]
    (a : ComposableArrows (X.obj (op ⦋m⦌)) n) :
    diagonalDescAt X cell (diagonalChart X s a) = cell s a := by
  let b := diagonalChart X s a
  have h : chartFactorization (C := X.obj (op ⦋m⦌)) b = ⟨n, s, inferInstance, a, rfl⟩ :=
    Subsingleton.elim _ _
  dsimp only [diagonalDescAt]
  rw [h]

include face in
private theorem diagonalDescAt_of_fac {m n : ℕ} (s : ⦋m⦌ ⟶ ⦋n⦌)
    (a : ComposableArrows (X.obj (op ⦋m⦌)) n) {P : SimplexCategory}
    (e : ⦋m⦌ ⟶ P) (i : P ⟶ ⦋n⦌) [Epi e] [Mono i] (h : e ≫ i = s) :
    diagonalDescAt X cell (diagonalChart X s a) = cell s a := by
  obtain ⟨p⟩ := P
  rw [← h, diagonalChart_face, face, diagonalDescAt_of_epi]

include face in
private theorem diagonalDescAt_chart {m n : ℕ} (s : ⦋m⦌ ⟶ ⦋n⦌)
    (a : ComposableArrows (X.obj (op ⦋m⦌)) n) :
    diagonalDescAt X cell (diagonalChart X s a) = cell s a :=
  diagonalDescAt_of_fac X cell face s a (factorThruImage s) (image.ι s) (image.fac s)

/-- Compatible maps on the exact fat cells descend to the mixed
underlying diagonal. -/
def diagonalDesc : diagonalNerve X ⟶ Y where
  app d := ↾fun a ↦ diagonalDescAt X cell (m := d.unop.len) a
  naturality d e k := by
    obtain ⟨m, rfl⟩ : ∃ n, d = op ⦋n⦌ := ⟨d.unop.len, congrArg op (SimplexCategory.mk_len _).symm⟩
    obtain ⟨l, rfl⟩ : ∃ n, e = op ⦋n⦌ := ⟨e.unop.len, congrArg op (SimplexCategory.mk_len _).symm⟩
    apply ConcreteCategory.hom_ext
    intro b
    obtain ⟨n, s, a, rfl⟩ := exists_diagonalChart X b
    change diagonalDescAt X cell ((diagonalNerve X).map k (diagonalChart X s a)) =
      Y.map k (diagonalDescAt X cell (diagonalChart X s a))
    rw [diagonalChart_map, diagonalDescAt_chart X cell face, diagonalDescAt_chart X cell face, vertical]

/-- The descended map restricts to the specified simplex value in each
genuine fat chart. -/
theorem diagonalDesc_chart {m n : ℕ} (s : ⦋m⦌ ⟶ ⦋n⦌)
    (a : ComposableArrows (X.obj (op ⦋m⦌)) n) :
    (diagonalDesc X cell face vertical).app _ (diagonalChart X s a) = cell s a :=
  diagonalDescAt_chart X cell face s a

/-- Compare maps of the mixed underlying diagonal on the genuine fat
charts. -/
theorem diagonalNerve_hom_ext {f g : diagonalNerve X ⟶ Y}
    (h : ∀ {m n : ℕ} (s : ⦋m⦌ ⟶ ⦋n⦌) (a : ComposableArrows (X.obj (op ⦋m⦌)) n),
      f.app _ (diagonalChart X s a) = g.app _ (diagonalChart X s a)) : f = g := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro b
  obtain ⟨m, rfl⟩ : ∃ n, d = op ⦋n⦌ := ⟨d.unop.len, congrArg op (SimplexCategory.mk_len _).symm⟩
  obtain ⟨n, s, a, rfl⟩ := exists_diagonalChart X b
  exact h s a

end

end HigherToposTheory.FreshIdentity
