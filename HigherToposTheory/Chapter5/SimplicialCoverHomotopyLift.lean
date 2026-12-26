module

public import HigherToposTheory.Chapter5.SimplicialCoveringHomology
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

import all HigherToposTheory.Chapter5.SimplicialCoveringHomology

/-!
# Deck equivariance of the lifted simplicial prism

These constructions supply equivariant homotopy data for the Wall finiteness
obstruction in [HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440).
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

variable {G : Type u} [Group G]

namespace simplicialCover

/-- The forward change of cover along a homotopy commutes with deck transformations. -/
lemma mulLeft_homotopyIso_hom {A : SSet.{u}} {α₀ α₁ : A ⟶ BG G}
    (H : SSet.Homotopy α₀ α₁) (g : G) :
    mulLeft α₀ g ≫ (homotopyIso H).hom = (homotopyIso H).hom ≫ mulLeft α₁ g := by
  ext n ⟨σ, x⟩
  exact Prod.ext rfl (mul_assoc g x _)

/-- The inverse change of cover along a homotopy commutes with deck transformations. -/
lemma mulLeft_homotopyIso_inv {A : SSet.{u}} {α₀ α₁ : A ⟶ BG G}
    (H : SSet.Homotopy α₀ α₁) (g : G) :
    mulLeft α₁ g ≫ (homotopyIso H).inv = (homotopyIso H).inv ≫ mulLeft α₀ g := by
  ext n ⟨σ, x⟩
  exact Prod.ext rfl (mul_assoc g x _)

/-- A deck transformation on the lifted prism acts on its cover factor and
commutes with the prism map. -/
lemma mulLeft_liftHomotopy {A B : SSet.{u}} {f₀ f₁ : A ⟶ B}
    (α : B ⟶ BG G) (H : SSet.Homotopy f₀ f₁) (g : G) :
    (mulLeft (f₀ ≫ α) g ▷ Δ[1]) ≫ (liftHomotopy α H).h =
      (liftHomotopy α H).h ≫ mulLeft α g := by
  ext n ⟨⟨σ, x⟩, τ⟩
  change ((mulLeft (f₀ ≫ α) g ▷ Δ[1]) ≫ (liftHomotopy α H).h).app n ((σ, x), τ) =
    ((liftHomotopy α H).h ≫ mulLeft α g).app n ((σ, x), τ)
  simp only [NatTrans.comp_app]
  refine Prod.ext rfl ?_
  change (if stdSimplex.asOrderHom τ 0 = 0 then g * x
    else (g * x) * (homotopyVertexLabel (homotopyPostcomp H α) (simplexVertex σ 0))⁻¹) =
      g * (if stdSimplex.asOrderHom τ 0 = 0 then x
        else x * (homotopyVertexLabel (homotopyPostcomp H α) (simplexVertex σ 0))⁻¹)
  split_ifs <;> simp only [mul_assoc]

/-- Each combinatorial component of the lifted prism commutes with the deck action,
even though it raises simplicial degree. -/
lemma mulLeft_liftHomotopy_component {A B : SSet.{u}} {f₀ f₁ : A ⟶ B}
    (α : B ⟶ BG G) (H : SSet.Homotopy f₀ f₁) (g : G) {n : ℕ} (i : Fin (n + 1)) :
    (mulLeft (f₀ ≫ α) g).app (op ⦋n⦌) ≫
        (liftHomotopy α H).toSimplicialObjectHomotopy.h i =
      (liftHomotopy α H).toSimplicialObjectHomotopy.h i ≫
        (mulLeft α g).app (op ⦋n + 1⦌) := by
  ext x
  let K := liftHomotopy α H
  let p := (SSet.prodStdSimplex₁.nonDegenerateEquiv i).1
  change ((yonedaEquiv.symm ((mulLeft (f₀ ≫ α) g).app _ x) ▷ Δ[1] ≫ K.h).app _ p) =
    (((yonedaEquiv.symm x ▷ Δ[1] ≫ K.h) ≫ mulLeft α g).app _ p)
  rw [← SSet.yonedaEquiv_symm_comp, MonoidalCategory.comp_whiskerRight, Category.assoc,
    mulLeft_liftHomotopy α H g, ← Category.assoc]

/-- The alternating-face chain homotopy of the lifted prism commutes with the
integral chain action of each deck transformation. -/
lemma mulLeft_liftHomotopy_chainComponent {A B : SSet.{u}} {f₀ f₁ : A ⟶ B}
    (α : B ⟶ BG G) (H : SSet.Homotopy f₀ f₁) (g : G) (i j : ℕ) :
    let R := AddCommGrpCat.of (ULift.{u} ℤ)
    let K := SSet.Homotopy.chainComplexMap (liftHomotopy α H) R
    (SSet.chainComplexMap (mulLeft (f₀ ≫ α) g) R).f i ≫ K.hom i j =
      K.hom i j ≫ (SSet.chainComplexMap (mulLeft α g) R).f j := by
  let F := Limits.sigmaConst.obj coeffInt.{u}
  let K := (liftHomotopy α H).toSimplicialObjectHomotopy.whiskerRight F
  change F.map ((mulLeft (f₀ ≫ α) g).app (op ⦋i⦌)) ≫
      SimplicialObject.Homotopy.ToChainHomotopy.hom K i j =
    SimplicialObject.Homotopy.ToChainHomotopy.hom K i j ≫
      F.map ((mulLeft α g).app (op ⦋j⦌))
  by_cases hij : i + 1 = j
  · subst j
    simp only [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq, Preadditive.comp_neg,
      Preadditive.neg_comp, Preadditive.comp_sum, Preadditive.sum_comp]
    congr 1
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    congr 1
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp, mulLeft_liftHomotopy_component]
  · simp [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq_zero K i j hij]

end simplicialCover

noncomputable section

/-- The chain map of a deck-equivariant morphism of simplicial covers. -/
private def coverChainMapOfDeckMap {A B : SSet.{u}} {α : A ⟶ BG G} {β : B ⟶ BG G}
    (f : simplicialCover α ⟶ simplicialCover β)
    (hf : ∀ g, simplicialCover.mulLeft α g ≫ f = f ≫ simplicialCover.mulLeft β g) :
    coverChainComplex α ⟶ coverChainComplex β :=
  liftChainMap (SSet.chainComplexMap f coeffInt.{u}) (fun g ↦ by
    rw [← Functor.map_comp, ← Functor.map_comp, hf g])

/-- Change of endpoint along a homotopy in `BG G`, on the actual covering chains. -/
def coverChainComplexHomotopyIso {A : SSet.{u}} {α₀ α₁ : A ⟶ BG G}
    (H : SSet.Homotopy α₀ α₁) : coverChainComplex α₀ ≅ coverChainComplex α₁ where
  hom := coverChainMapOfDeckMap (simplicialCover.homotopyIso H).hom
    (simplicialCover.mulLeft_homotopyIso_hom H)
  inv := coverChainMapOfDeckMap (simplicialCover.homotopyIso H).inv
    (simplicialCover.mulLeft_homotopyIso_inv H)
  hom_inv_id := by
    ext n x
    let F := (SSet.chainComplexFunctor AddCommGrpCat.{u}).obj coeffInt.{u}
    let he := F.mapIso (simplicialCover.homotopyIso H)
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom he.hom_inv_id n) x
  inv_hom_id := by
    ext n x
    let F := (SSet.chainComplexFunctor AddCommGrpCat.{u}).obj coeffInt.{u}
    let he := F.mapIso (simplicialCover.homotopyIso H)
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom he.inv_hom_id n) x

/-- The actual lifted prism induces a `ℤ[G]`-linear chain homotopy to the
second endpoint composed with the change of cover. -/
def coverChainComplexMap_liftHomotopy {A B : SSet.{u}} {f₀ f₁ : A ⟶ B}
    (α : B ⟶ BG G) (H : SSet.Homotopy f₀ f₁) :
    _root_.Homotopy (coverChainComplexMap f₀ α)
      ((coverChainComplexHomotopyIso (simplicialCover.homotopyPostcomp H α)).hom ≫
        coverChainComplexMap f₁ α) := by
  let K := SSet.Homotopy.chainComplexMap (simplicialCover.liftHomotopy α H) coeffInt.{u}
  let component (i j : ℕ) : (coverChainComplex (f₀ ≫ α)).X i ⟶
      (coverChainComplex α).X j :=
    liftChainHomotopyComponent
      (actC := fun g ↦ SSet.chainComplexMap (simplicialCover.mulLeft (f₀ ≫ α) g) coeffInt.{u})
      (actD := fun g ↦ SSet.chainComplexMap (simplicialCover.mulLeft α g) coeffInt.{u})
      (hC1 := by simp [simplicialCover.mulLeft_one])
      (hCmul := fun g h ↦ by simp [simplicialCover.mulLeft_mul])
      (hD1 := by simp [simplicialCover.mulLeft_one])
      (hDmul := fun g h ↦ by simp [simplicialCover.mulLeft_mul])
      (K.hom i j) (fun g ↦ simplicialCover.mulLeft_liftHomotopy_chainComponent α H g i j)
  refine { hom := component, zero := ?_, comm := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom (K.zero i j hij) x
  · intro i
    apply ConcreteCategory.hom_ext
    intro x
    have hi := K.comm i
    have hcomp :
        SSet.chainComplexMap ((simplicialCover.homotopyIso
        (simplicialCover.homotopyPostcomp H α)).hom ≫ simplicialCover.map f₁ α) coeffInt.{u} =
        SSet.chainComplexMap (simplicialCover.homotopyIso
          (simplicialCover.homotopyPostcomp H α)).hom coeffInt.{u} ≫
        SSet.chainComplexMap (simplicialCover.map f₁ α) coeffInt.{u} :=
      Functor.map_comp _ _ _
    rw [HomologicalComplex.congr_hom hcomp i] at hi
    exact ConcreteCategory.congr_hom hi x

/-- Forgetting the group-ring structure recovers Mathlib's alternating-face
component of the actual lifted prism. -/
private lemma coverChainComplexMap_liftHomotopy_hom_apply {A B : SSet.{u}} {f₀ f₁ : A ⟶ B}
    (α : B ⟶ BG G) (H : SSet.Homotopy f₀ f₁) (i j : ℕ)
    (x : (coverChainComplex (f₀ ≫ α)).X i) :
    (coverChainComplexMap_liftHomotopy α H).hom i j x =
      (SSet.Homotopy.chainComplexMap (simplicialCover.liftHomotopy α H)
        (AddCommGrpCat.of (ULift.{u} ℤ))).hom i j x := rfl

/-- The normalized chain map of a deck-equivariant morphism of simplicial covers. -/
private def coverNormalizedChainMapOfDeckMap {A B : SSet.{u}} {α : A ⟶ BG G} {β : B ⟶ BG G}
    (f : simplicialCover α ⟶ simplicialCover β)
    (hf : ∀ g, simplicialCover.mulLeft α g ≫ f = f ≫ simplicialCover.mulLeft β g) :
    coverNormalizedChainComplex α ⟶ coverNormalizedChainComplex β :=
  liftChainMap (SSet.normalizedChainComplexMap f coeffInt.{u}) (fun g ↦ by
    change (SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map _ ≫
      (SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map _ =
      (SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map _ ≫
        (SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map _
    rw [← Functor.map_comp, ← Functor.map_comp, hf g])

private lemma coverChainMapOfDeckMap_toNormalized {A B : SSet.{u}}
    {α : A ⟶ BG G} {β : B ⟶ BG G}
    (f : simplicialCover α ⟶ simplicialCover β)
    (hf : ∀ g, simplicialCover.mulLeft α g ≫ f = f ≫ simplicialCover.mulLeft β g) :
    coverChainMapOfDeckMap f hf ≫ coverToNormalized β =
      coverToNormalized α ≫ coverNormalizedChainMapOfDeckMap f hf := by
  ext n x
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    ((SSet.toNormalizedChainComplexNatTrans coeffInt.{u}).naturality f) n) x

/-- Change of endpoint along a homotopy in `BG G`, on normalized covering chains. -/
def coverNormalizedChainComplexHomotopyIso {A : SSet.{u}} {α₀ α₁ : A ⟶ BG G}
    (H : SSet.Homotopy α₀ α₁) : coverNormalizedChainComplex α₀ ≅ coverNormalizedChainComplex α₁ where
  hom := coverNormalizedChainMapOfDeckMap (simplicialCover.homotopyIso H).hom
    (simplicialCover.mulLeft_homotopyIso_hom H)
  inv := coverNormalizedChainMapOfDeckMap (simplicialCover.homotopyIso H).inv
    (simplicialCover.mulLeft_homotopyIso_inv H)
  hom_inv_id := by
    ext n x
    let he := (SSet.normalizedChainComplexFunctorObj coeffInt.{u}).mapIso
      (simplicialCover.homotopyIso H)
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom he.hom_inv_id n) x
  inv_hom_id := by
    ext n x
    let he := (SSet.normalizedChainComplexFunctorObj coeffInt.{u}).mapIso
      (simplicialCover.homotopyIso H)
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom he.inv_hom_id n) x

/-- The lifted prism induces a homotopy on normalized covering chains by composing
with the source section and target projection. -/
def coverNormalizedChainComplexMap_liftHomotopy {A B : SSet.{u}} {f₀ f₁ : A ⟶ B}
    (α : B ⟶ BG G) (H : SSet.Homotopy f₀ f₁) :
    _root_.Homotopy (coverNormalizedChainComplexMap f₀ α)
      ((coverNormalizedChainComplexHomotopyIso (simplicialCover.homotopyPostcomp H α)).hom ≫
        coverNormalizedChainComplexMap f₁ α) := by
  let e := simplicialCover.homotopyIso (simplicialCover.homotopyPostcomp H α)
  let E := coverChainComplexHomotopyIso (simplicialCover.homotopyPostcomp H α)
  let N := coverNormalizedChainComplexHomotopyIso (simplicialCover.homotopyPostcomp H α)
  let K := ((coverChainComplexMap_liftHomotopy α H).compRight
    (coverToNormalized α)).compLeft (coverFromNormalized (f₀ ≫ α))
  have hsplit : coverFromNormalized (f₀ ≫ α) ≫ coverToNormalized (f₀ ≫ α) = 𝟙 _ := by
    ext n x
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      ((simplicialCover (f₀ ≫ α)).fromNormalizedChainComplex_toNormalizedChainComplex coeffInt.{u}) n) x
  have hnat (f : A ⟶ B) :
      coverChainComplexMap f α ≫ coverToNormalized α =
        coverToNormalized (f ≫ α) ≫ coverNormalizedChainComplexMap f α :=
    coverChainMapOfDeckMap_toNormalized (simplicialCover.map f α) (simplicialCover.mulLeft_map f α)
  have he : E.hom ≫ coverToNormalized (f₁ ≫ α) = coverToNormalized (f₀ ≫ α) ≫ N.hom :=
    coverChainMapOfDeckMap_toNormalized e.hom
      (simplicialCover.mulLeft_homotopyIso_hom (simplicialCover.homotopyPostcomp H α))
  have h₀ : coverFromNormalized (f₀ ≫ α) ≫ (coverChainComplexMap f₀ α ≫ coverToNormalized α) =
      coverNormalizedChainComplexMap f₀ α := by
    rw [hnat, ← Category.assoc, hsplit, Category.id_comp]
  have h₁ : coverFromNormalized (f₀ ≫ α) ≫
      ((E.hom ≫ coverChainComplexMap f₁ α) ≫ coverToNormalized α) =
        N.hom ≫ coverNormalizedChainComplexMap f₁ α := by
    rw [Category.assoc E.hom, hnat, ← Category.assoc E.hom, he,
      Category.assoc, ← Category.assoc (coverFromNormalized (f₀ ≫ α)), hsplit, Category.id_comp]
  refine { hom := K.hom, zero := K.zero, comm := fun i ↦ ?_ }
  have hi := K.comm i
  rw [HomologicalComplex.congr_hom h₀ i, HomologicalComplex.congr_hom h₁ i] at hi
  exact hi

end

end HigherToposTheory
