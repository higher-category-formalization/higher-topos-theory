module

public import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
public import HigherToposTheory.Chapter1.DiagramModelStructures
import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerRealization
import LeanFormalizations.CompleteSegalSpaces.ReedyExternalProductLifting
import LeanFormalizations.CompleteSegalSpaces.ReedyLiftIteration
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Homotopy invariance of the bisimplicial diagonal for HTT A.3.6.15

For the diagonal comparison on frame-closed presheaves in the Dugger
presentation step of HTT Proposition A.3.6.15 (printed p. 903), a
degreewise weak equivalence of bisimplicial sets induces a weak equivalence
on their diagonals. We exhibit the right adjoint of the diagonal functor,
check that it sends Kan fibrations to Reedy fibrations via exterior
pushout-products, deduce that the diagonal preserves injective trivial
cofibrations by relative Reedy lifting, and conclude for arbitrary
degreewise weak equivalences by Ken Brown's lemma in the injective diagram
model structure.
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra Opposite MorphismProperty SSet
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit.Dugger

noncomputable section

/-- The diagonal simplicial set of a bisimplicial set `SimplexCategoryᵒᵖ ⥤ SSet.{u}`. -/
@[expose] def bisimplicialDiagonal : (SimplexCategoryᵒᵖ ⥤ SSet.{u}) ⥤ SSet.{u} :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ (Type u)).obj (Functor.diag SimplexCategoryᵒᵖ)

private def stdSimplexId (n : SimplexCategoryᵒᵖ) : (stdSimplex.{u}.obj n.unop).obj n :=
  stdSimplex.objEquiv.symm (𝟙 n.unop)

private theorem stdSimplex_objEquiv_map {m : SimplexCategory} {q₁ q₂ : SimplexCategoryᵒᵖ}
    (γ : q₁ ⟶ q₂) (a : (stdSimplex.{u}.obj m).obj q₁) :
    stdSimplex.objEquiv ((stdSimplex.{u}.obj m).map γ a) =
      γ.unop ≫ stdSimplex.objEquiv a := by
  apply stdSimplex.objEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  rfl

private theorem stdSimplex_map_comp_objEquiv {m₁ m₂ : SimplexCategory} {q : SimplexCategoryᵒᵖ}
    (α : m₁ ⟶ m₂) (a : (stdSimplex.{u}.obj m₁).obj q) :
    stdSimplex.objEquiv ((stdSimplex.{u}.map α).app q a) =
      stdSimplex.objEquiv a ≫ α := by
  apply stdSimplex.objEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  rfl

private abbrev diagRightHom (K : SSet.{u}) (m d : SimplexCategoryᵒᵖ) : Type u :=
  stdSimplex.obj m.unop ⊗ stdSimplex.obj d.unop ⟶ K

private def diagRightObj (K : SSet.{u}) : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj m :=
    { obj d := diagRightHom K m d
      map {d₁ d₂} β := ↾fun g ↦ (stdSimplex.obj m.unop ◁ stdSimplex.map β.unop) ≫ g
      map_id d := by
        apply ConcreteCategory.hom_ext
        intro g
        simp
      map_comp {d₁ d₂ d₃} β₁ β₂ := by
        apply ConcreteCategory.hom_ext
        intro g
        dsimp
        rw [stdSimplex.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc] }
  map {m₁ m₂} α :=
    { app d := ↾fun g ↦ (stdSimplex.map α.unop ▷ stdSimplex.obj d.unop) ≫ g
      naturality {d₁ d₂} β := by
        apply ConcreteCategory.hom_ext
        intro g
        dsimp
        rw [← Category.assoc, ← Category.assoc, MonoidalCategory.whisker_exchange] }
  map_id m := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro g
    simp
  map_comp {m₁ m₂ m₃} α₁ α₂ := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro g
    dsimp
    rw [stdSimplex.map_comp, comp_whiskerRight, Category.assoc]

/-- Right adjoint to `bisimplicialDiagonal`, sending `K` in bidegree `(m, d)` to
simplicial maps `Δ[m] × Δ[d] ⟶ K`. -/
def bisimplicialDiagonalRight : SSet.{u} ⥤ (SimplexCategoryᵒᵖ ⥤ SSet.{u}) where
  obj := diagRightObj
  map {K₁ K₂} p :=
    { app m :=
        { app d := ↾fun (g : diagRightHom K₁ m d) ↦ g ≫ p
          naturality {d₁ d₂} β := by
            apply ConcreteCategory.hom_ext
            intro (g : diagRightHom K₁ m d₁)
            change ((stdSimplex.obj m.unop ◁ stdSimplex.map β.unop) ≫ g) ≫ p =
              (stdSimplex.obj m.unop ◁ stdSimplex.map β.unop) ≫ g ≫ p
            exact Category.assoc _ _ _ }
      naturality {m₁ m₂} α := by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        intro (g : diagRightHom K₁ m₁ d)
        change ((stdSimplex.map α.unop ▷ stdSimplex.obj d.unop) ≫ g) ≫ p =
          (stdSimplex.map α.unop ▷ stdSimplex.obj d.unop) ≫ g ≫ p
        exact Category.assoc _ _ _ }

private def diagToRight {X : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {K : SSet.{u}}
    (u : bisimplicialDiagonal.obj X ⟶ K) : X ⟶ bisimplicialDiagonalRight.obj K where
  app m :=
    { app d := ↾fun x ↦
        ({ app q := ↾fun p ↦
             u.app q (((X.map (stdSimplex.objEquiv p.1).op).app q)
               ((X.obj m).map (stdSimplex.objEquiv p.2).op x))
           naturality := fun {q₁ q₂} γ ↦ by
             apply ConcreteCategory.hom_ext
             rintro ⟨a, b⟩
             have ha := stdSimplex_objEquiv_map γ a
             have hb := stdSimplex_objEquiv_map γ b
             have hnat := u.naturality_apply γ
               (((X.map (stdSimplex.objEquiv a).op).app q₁)
                 ((X.obj m).map (stdSimplex.objEquiv b).op x))
             refine Eq.trans ?_ hnat
             apply congrArg (u.app q₂)
             have hα : (stdSimplex.objEquiv ((stdSimplex.obj m.unop).map γ a)).op =
                 (stdSimplex.objEquiv a).op ≫ γ := by
               rw [ha, op_comp, Quiver.Hom.op_unop]
             have hβ : (stdSimplex.objEquiv ((stdSimplex.obj d.unop).map γ b)).op =
                 (stdSimplex.objEquiv b).op ≫ γ := by
               rw [hb, op_comp, Quiver.Hom.op_unop]
             change ((X.map (stdSimplex.objEquiv ((stdSimplex.obj m.unop).map γ a)).op).app q₂)
               ((X.obj m).map (stdSimplex.objEquiv ((stdSimplex.obj d.unop).map γ b)).op x) =
               ((bisimplicialDiagonal.obj X).map γ)
                 (((X.map (stdSimplex.objEquiv a).op).app q₁)
                   ((X.obj m).map (stdSimplex.objEquiv b).op x))
             rw [hα, hβ, X.map_comp, (X.obj m).map_comp]
             simp only [NatTrans.comp_app, types_comp_apply]
             rw [(X.map (stdSimplex.objEquiv a).op).naturality_apply γ]
             exact (X.map γ).naturality_apply γ _ } : diagRightHom K m d)
      naturality {d₁ d₂} β := by
        apply ConcreteCategory.hom_ext
        intro x
        apply NatTrans.ext
        funext q
        apply ConcreteCategory.hom_ext
        rintro ⟨a, b⟩
        change u.app q (((X.map (stdSimplex.objEquiv a).op).app q)
          ((X.obj m).map (stdSimplex.objEquiv b).op ((X.obj m).map β x))) =
          u.app q (((X.map (stdSimplex.objEquiv a).op).app q)
            ((X.obj m).map (stdSimplex.objEquiv ((stdSimplex.map β.unop).app q b)).op x))
        rw [stdSimplex_map_comp_objEquiv, op_comp, (X.obj m).map_comp, Quiver.Hom.op_unop]
        rfl }
  naturality {m₁ m₂} α := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    change u.app q (((X.map (stdSimplex.objEquiv a).op).app q)
      ((X.obj m₂).map (stdSimplex.objEquiv b).op ((X.map α).app d x))) =
      u.app q (((X.map (stdSimplex.objEquiv ((stdSimplex.map α.unop).app q a)).op).app q)
        ((X.obj m₁).map (stdSimplex.objEquiv b).op x))
    rw [stdSimplex_map_comp_objEquiv, op_comp, X.map_comp, Quiver.Hom.op_unop]
    simp only [NatTrans.comp_app, types_comp_apply]
    rw [(X.map α).naturality_apply]

private def rightToDiag {X : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {K : SSet.{u}}
    (v : X ⟶ bisimplicialDiagonalRight.obj K) : bisimplicialDiagonal.obj X ⟶ K where
  app n := ↾fun y ↦
    (show diagRightHom K n n from (v.app n).app n y).app n (stdSimplexId n, stdSimplexId n)
  naturality {n₁ n₂} γ := by
    apply ConcreteCategory.hom_ext
    intro y
    have h₁ : (show diagRightHom K n₂ n₂ from
        (v.app n₂).app n₂ (((X.map γ).app n₂) ((X.obj n₁).map γ y))) =
        (stdSimplex.map γ.unop ▷ _) ≫
          (show diagRightHom K n₁ n₂ from (v.app n₁).app n₂ ((X.obj n₁).map γ y)) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality γ) n₂)
        ((X.obj n₁).map γ y)
    have h₂ : (show diagRightHom K n₁ n₂ from (v.app n₁).app n₂ ((X.obj n₁).map γ y)) =
        (_ ◁ stdSimplex.map γ.unop) ≫
          (show diagRightHom K n₁ n₁ from (v.app n₁).app n₁ y) :=
      ConcreteCategory.congr_hom ((v.app n₁).naturality γ) y
    have heq : (show diagRightHom K n₂ n₂ from
        (v.app n₂).app n₂ (((X.map γ).app n₂) ((X.obj n₁).map γ y))) =
        (stdSimplex.map γ.unop ⊗ₘ stdSimplex.map γ.unop) ≫
          (show diagRightHom K n₁ n₁ from (v.app n₁).app n₁ y) := by
      rw [h₁, h₂, ← Category.assoc, tensorHom_def]
    let p₂ : (stdSimplex.{u}.obj n₂.unop ⊗ stdSimplex.{u}.obj n₂.unop).obj n₂ :=
      (stdSimplexId n₂, stdSimplexId n₂)
    have hdiag : ((bisimplicialDiagonal.obj X).map γ) y =
        ((X.map γ).app n₂) ((X.obj n₁).map γ y) :=
      ((X.map γ).naturality_apply γ y).symm
    have happ := ConcreteCategory.congr_hom (NatTrans.congr_app heq n₂) p₂
    dsimp only [types_comp_apply]
    rw [hdiag]
    refine happ.trans ?_
    let g : diagRightHom K n₁ n₁ := (v.app n₁).app n₁ y
    let p₁ : (stdSimplex.{u}.obj n₁.unop ⊗ stdSimplex.{u}.obj n₁.unop).obj n₁ :=
      (stdSimplexId n₁, stdSimplexId n₁)
    have hnat := g.naturality_apply γ p₁
    refine Eq.trans ?_ hnat
    change g.app n₂ (((stdSimplex.map γ.unop ⊗ₘ stdSimplex.map γ.unop).app n₂) p₂) =
      g.app n₂ (((stdSimplex.obj n₁.unop ⊗ stdSimplex.obj n₁.unop).map γ) p₁)
    apply congrArg (g.app n₂)
    apply Prod.ext
    · apply stdSimplex.objEquiv.injective
      change stdSimplex.objEquiv ((stdSimplex.map γ.unop).app n₂ (stdSimplexId n₂)) =
        stdSimplex.objEquiv ((stdSimplex.obj n₁.unop).map γ (stdSimplexId n₁))
      rw [stdSimplex_map_comp_objEquiv, stdSimplex_objEquiv_map]
      simp [stdSimplexId]
    · apply stdSimplex.objEquiv.injective
      change stdSimplex.objEquiv ((stdSimplex.map γ.unop).app n₂ (stdSimplexId n₂)) =
        stdSimplex.objEquiv ((stdSimplex.obj n₁.unop).map γ (stdSimplexId n₁))
      rw [stdSimplex_map_comp_objEquiv, stdSimplex_objEquiv_map]
      simp [stdSimplexId]

/-- The adjunction `bisimplicialDiagonal ⊣ bisimplicialDiagonalRight`. -/
def bisimplicialDiagonalAdjunction :
    bisimplicialDiagonal.{u} ⊣ bisimplicialDiagonalRight.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv X K :=
        { toFun := diagToRight
          invFun := rightToDiag
          left_inv u := by
            apply NatTrans.ext
            funext n
            apply ConcreteCategory.hom_ext
            intro y
            change u.app n (((X.map (stdSimplex.objEquiv (stdSimplexId n)).op).app n)
              ((X.obj n).map (stdSimplex.objEquiv (stdSimplexId n)).op y)) = u.app n y
            dsimp only [stdSimplexId]
            rw [Equiv.apply_symm_apply, op_id, X.map_id, (X.obj n).map_id]
            rfl
          right_inv v := by
            apply NatTrans.ext
            funext m
            apply NatTrans.ext
            funext d
            apply ConcreteCategory.hom_ext
            intro x
            apply NatTrans.ext
            funext q
            apply ConcreteCategory.hom_ext
            intro ab
            let α := stdSimplex.objEquiv ab.1
            let β := stdSimplex.objEquiv ab.2
            have h₁ : (show diagRightHom K q q from
                (v.app q).app q (((X.map α.op).app q) ((X.obj m).map β.op x))) =
                (stdSimplex.map α ▷ _) ≫
                  (show diagRightHom K m q from (v.app m).app q ((X.obj m).map β.op x)) :=
              ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality α.op) q)
                ((X.obj m).map β.op x)
            have h₂ : (show diagRightHom K m q from (v.app m).app q ((X.obj m).map β.op x)) =
                (_ ◁ stdSimplex.map β) ≫
                  (show diagRightHom K m d from (v.app m).app d x) :=
              ConcreteCategory.congr_hom ((v.app m).naturality β.op) x
            have heq : (show diagRightHom K q q from
                (v.app q).app q (((X.map α.op).app q) ((X.obj m).map β.op x))) =
                (stdSimplex.map α ⊗ₘ stdSimplex.map β) ≫
                  (show diagRightHom K m d from (v.app m).app d x) := by
              rw [h₁, h₂, ← Category.assoc, tensorHom_def]
            let p₀ : (stdSimplex.{u}.obj q.unop ⊗ stdSimplex.{u}.obj q.unop).obj q :=
              (stdSimplexId q, stdSimplexId q)
            have happ := ConcreteCategory.congr_hom (NatTrans.congr_app heq q) p₀
            let g : diagRightHom K m d := (v.app m).app d x
            change (show diagRightHom K q q from
              (v.app q).app q (((X.map α.op).app q) ((X.obj m).map β.op x))).app q p₀ =
              g.app q ab
            refine happ.trans ?_
            change g.app q (((stdSimplex.map α ⊗ₘ stdSimplex.map β).app q) p₀) = g.app q ab
            apply congrArg (g.app q)
            apply Prod.ext
            · apply stdSimplex.objEquiv.injective
              change stdSimplex.objEquiv ((stdSimplex.map α).app q (stdSimplexId q)) = α
              rw [stdSimplex_map_comp_objEquiv]
              simp [stdSimplexId]
            · apply stdSimplex.objEquiv.injective
              change stdSimplex.objEquiv ((stdSimplex.map β).app q (stdSimplexId q)) = β
              rw [stdSimplex_map_comp_objEquiv]
              simp [stdSimplexId] }
      homEquiv_naturality_left_symm {X₁ X₂ K} f v := by
        apply NatTrans.ext
        funext n
        apply ConcreteCategory.hom_ext
        intro y
        rfl
      homEquiv_naturality_right {X K₁ K₂} u p := by
        apply NatTrans.ext
        funext m
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        intro x
        apply NatTrans.ext
        funext q
        apply ConcreteCategory.hom_ext
        intro ab
        rfl }

private def diagExternalProductIso (A B : SSet.{u}) :
    bisimplicialDiagonal.obj ((simplicialSpaceExternalProduct.obj A).obj B) ≅ A ⊗ B :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    rfl

section KanQuillen

attribute [local instance] kanQuillenModelCategory

private theorem trivialCofibrations_bisimplicialDiagonal_externalPushoutProduct
    {A A' B B' : SSet.{u}} (i : A ⟶ A') [Mono i] (j : B ⟶ B') [Mono j]
    (hj : WeakEquivalence j) :
    trivialCofibrations SSet.{u}
      (bisimplicialDiagonal.map
        (Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct i j).ι) := by
  let := bisimplicialDiagonalAdjunction.{u}.leftAdjoint_preservesColimits
  let E := Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct i j
  let e₀₀ := diagExternalProductIso A B
  let e₁₀ := diagExternalProductIso A' B
  let e₀₁ := diagExternalProductIso A B'
  let e₁₁ := diagExternalProductIso A' B'
  have hfst : e₀₀.inv ≫ bisimplicialDiagonal.map
      ((simplicialSpaceExternalProduct.map i).app B) ≫ e₁₀.hom = i ▷ B := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    rfl
  have hsnd : e₀₀.inv ≫ bisimplicialDiagonal.map
      ((simplicialSpaceExternalProduct.obj A).map j) ≫ e₀₁.hom = A ◁ j := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    rfl
  have hpush : IsPushout (i ▷ B) (A ◁ j)
      (e₁₀.inv ≫ bisimplicialDiagonal.map E.inl)
      (e₀₁.inv ≫ bisimplicialDiagonal.map E.inr) := by
    refine IsPushout.of_iso (E.isPushout.map bisimplicialDiagonal) e₀₀ e₁₀ e₀₁ (Iso.refl _)
      ?_ ?_ (by simp) (by simp)
    · rw [← hfst, Iso.hom_inv_id_assoc]
    · rw [← hsnd, Iso.hom_inv_id_assoc]
  let P : (curriedTensor SSet.{u}).PushoutObjObj i j :=
    { pt := bisimplicialDiagonal.obj E.pt
      inl := e₁₀.inv ≫ bisimplicialDiagonal.map E.inl
      inr := e₀₁.inv ≫ bisimplicialDiagonal.map E.inr
      ι := bisimplicialDiagonal.map E.ι ≫ e₁₁.hom
      isPushout := hpush
      inl_ι := by
        rw [Category.assoc, ← Functor.map_comp_assoc, E.inl_ι]
        apply NatTrans.ext
        funext n
        apply ConcreteCategory.hom_ext
        rintro ⟨a, b⟩
        rfl
      inr_ι := by
        rw [Category.assoc, ← Functor.map_comp_assoc, E.inr_ι]
        apply NatTrans.ext
        funext n
        apply ConcreteCategory.hom_ext
        rintro ⟨a, b⟩
        rfl }
  have hci : Cofibration i := (modelCategoryQuillen.cofibration_iff i).2 inferInstance
  have hcj : Cofibration j := (modelCategoryQuillen.cofibration_iff j).2 inferInstance
  have hP := (kanQuillen_cartesian_pushoutProduct P hci hcj).2 (Or.inr hj)
  have heq : bisimplicialDiagonal.map E.ι = P.ι ≫ e₁₁.inv := by
    simp [P]
  rw [heq]
  exact (trivialCofibrations SSet.{u}).comp_mem _ _ hP
    ((trivialCofibrations SSet.{u}).of_isIso e₁₁.inv)

private theorem isReedyFibration_bisimplicialDiagonalRight {K₁ K₂ : SSet.{u}}
    (p : K₁ ⟶ K₂) (hp : fibrations SSet.{u} p) :
    IsReedyFibration (bisimplicialDiagonalRight.map p) := by
  rw [isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp]
  rintro _ _ g ⟨⟨n, m, k⟩⟩
  apply (bisimplicialDiagonalAdjunction.hasLiftingProperty_iff _ p).1
  have hJ : modelCategoryQuillen.J.{u} (SSet.horn.{u} (m + 1) k).ι :=
    SSet.modelCategoryQuillen.horn_ι_mem_J (m + 1) k
  have htriv : trivialCofibrations SSet.{u} (SSet.horn.{u} (m + 1) k).ι := by
    rw [← fibrations_llp]
    intro A B q hq
    exact ((SSet.modelCategoryQuillen.fibration_iff q).1 ((fibration_iff q).2 hq)) _ hJ
  have hj : WeakEquivalence (SSet.horn.{u} (m + 1) k).ι :=
    (weakEquivalence_iff _).2 htriv.2
  exact hasLiftingProperty_of_wfs _ _
    (trivialCofibrations_bisimplicialDiagonal_externalPushoutProduct
      (SSet.boundary.{u} n).ι (SSet.horn.{u} (m + 1) k).ι hj) hp

private theorem trivialCofibrations_relativeLatchingStage {A B : SimplexCategoryᵒᵖ ⥤ SSet.{u}}
    (f : A ⟶ B) (hf : ∀ n : ℕ, trivialCofibrations SSet.{u} (f.app (op ⦋n⦌)))
    (n k : ℕ) (hk : k ≤ n) :
    trivialCofibrations SSet.{u} (relativeLatchingStage f n k).ι := by
  have hzero (d : ℕ) :
      trivialCofibrations SSet.{u} (relativeLatchingStage f d 0).ι := by
    rw [relativeLatchingStage_zero]
    have hfd := hf d
    let : Mono (f.app (op ⦋d⦌)) := (modelCategoryQuillen.cofibration_iff _).1
      ((cofibration_iff _).2 hfd.1)
    have hmono : cofibrations SSet.{u} (SSet.Subcomplex.range (f.app (op ⦋d⦌))).ι :=
      (cofibration_iff _).1 ((modelCategoryQuillen.cofibration_iff _).2 inferInstance)
    refine ⟨hmono, (weakEquivalences SSet.{u}).of_precomp
      (SSet.Subcomplex.toRange (f.app (op ⦋d⦌))) _
      ((weakEquivalences SSet.{u}).of_isIso _) ?_⟩
    simpa only [Subfunctor.toRange_ι] using hfd.2
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact hzero 0
  | succ n ih =>
    induction k with
    | zero => exact hzero (n + 1)
    | succ k step =>
      let i : Fin (n + 1) := ⟨k, hk⟩
      have hpush := (trivialCofibrations SSet.{u}).of_isPushout
        (relativeLatchingStage.isPushout f i) (ih k (by omega))
      have hmono : cofibrations SSet.{u} (relativeLatchingStage f (n + 1) (i.val + 1)).ι :=
        (cofibration_iff _).1 ((modelCategoryQuillen.cofibration_iff _).2 inferInstance)
      refine ⟨hmono, (weakEquivalences SSet.{u}).of_precomp
        (relativeLatchingStage.step f i) _ hpush.2 ?_⟩
      change weakEquivalences SSet.{u}
        (relativeLatchingStage.step f i ≫ (relativeLatchingStage f (n + 1) (i.val + 1)).ι)
      rw [relativeLatchingStage.step_ι]
      exact (step (by omega)).2

private theorem bisimplicialDiagonal_map_trivialCofibration {A B : SimplexCategoryᵒᵖ ⥤ SSet.{u}}
    (f : A ⟶ B) (hf : ∀ m, trivialCofibrations SSet.{u} (f.app m)) :
    trivialCofibrations SSet.{u} (bisimplicialDiagonal.map f) := by
  rw [← fibrations_llp]
  intro K₁ K₂ p hp
  apply (bisimplicialDiagonalAdjunction.hasLiftingProperty_iff f p).2
  have hreedy := isReedyFibration_bisimplicialDiagonalRight p hp
  have hmono (n : ℕ) : Mono (f.app (op ⦋n⦌)) :=
    (modelCategoryQuillen.cofibration_iff _).1 ((cofibration_iff _).2 (hf (op ⦋n⦌)).1)
  refine hasLiftingProperty_of_relativeLatching_relativeMatching hmono fun n ↦ ?_
  have hlatch : trivialCofibrations SSet.{u} (relativeLatchingDomain f n).ι :=
    trivialCofibrations_relativeLatchingStage f (fun k ↦ hf (op ⦋k⦌)) n n le_rfl
  have hmatch : fibrations SSet.{u}
      (relativeMatchingMap (bisimplicialDiagonalRight.map p) n) :=
    (fibration_iff _).1 (hreedy n)
  exact hasLiftingProperty_of_wfs _ _ hlatch hmatch

private theorem mono_of_isInitial_sSet {I K : SSet.{u}} (hI : IsInitial I) (f : I ⟶ K) :
    Mono f := by
  have heq : (hI.uniqueUpToIso initialIsInitial).hom ≫ initial.to K = f := hI.hom_ext _ _
  rw [← heq]
  exact mono_comp _ _

/-- Any degreewise weak equivalence of bisimplicial sets induces a weak
equivalence on their diagonals in the Kan–Quillen model structure. -/
theorem bisimplicialDiagonal_map_weakEquivalence {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}}
    (f : X ⟶ Y) (hf : ∀ m, WeakEquivalence (f.app m)) :
    WeakEquivalence (bisimplicialDiagonal.map f) := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsSmall.{u} modelCategoryQuillen.I.{u} := smallBoundary
  let : IsSmall.{u} modelCategoryQuillen.J.{u} := by
    let : Small.{u} ℕ := small_lift.{0, 0, u} _
    let (n : ℕ) : Small.{u} (Fin (n + 2)) := small_lift.{0, 0, u} _
    unfold modelCategoryQuillen.J
    infer_instance
  have hJ : modelCategoryQuillen.J.{u}.rlp = fibrations SSet.{u} := rfl
  let J := AsSmall.{u} SimplexCategoryᵒᵖ
  let eqv : (J ⥤ SSet.{u}) ≌ (SimplexCategoryᵒᵖ ⥤ SSet.{u}) :=
    (AsSmall.equiv.{0, 0, u} (C := SimplexCategoryᵒᵖ)).symm.congrLeft
  let adjJ : (eqv.functor ⋙ bisimplicialDiagonal.{u}) ⊣
      (bisimplicialDiagonalRight.{u} ⋙ eqv.inverse) :=
    eqv.toAdjunction.comp bisimplicialDiagonalAdjunction.{u}
  obtain ⟨mInj, _, _, _, _, hcof, hwe, _⟩ :=
    exists_injectiveDiagramModelCategory J SSet.{u}
      modelCategoryQuillen.I.{u} modelCategoryQuillen.J.{u} boundary_rlp hJ
  have q : @IsQuillenAdjunction _ _ _ _ mInj kanQuillenModelCategory _ _ adjJ := by
    let := mInj
    refine ⟨?_, ?_⟩
    · intro A B i hi
      rw [hcof] at hi
      apply (cofibration_iff _).1
      apply (modelCategoryQuillen.cofibration_iff _).2
      rw [NatTrans.mono_iff_mono_app]
      intro n
      have hn : Mono ((eqv.functor.map i).app n) :=
        (modelCategoryQuillen.cofibration_iff _).1 ((cofibration_iff _).2 (hi (AsSmall.up.obj n)))
      exact (NatTrans.mono_iff_mono_app ((eqv.functor.map i).app n)).1 hn n
    · intro A B i hi
      obtain ⟨hci, hwi⟩ := hi
      rw [hcof] at hci
      rw [hwe] at hwi
      exact bisimplicialDiagonal_map_trivialCofibration (eqv.functor.map i)
        fun m ↦ ⟨hci (AsSmall.up.obj m), hwi (AsSmall.up.obj m)⟩
  let := mInj
  let X' : J ⥤ SSet.{u} := eqv.inverse.obj X
  let Y' : J ⥤ SSet.{u} := eqv.inverse.obj Y
  have hcX : IsCofibrant X' := by
    rw [isCofibrant_iff, cofibration_iff, hcof]
    intro m
    have hInit : IsInitial ((⊥_ (J ⥤ SSet.{u})).obj m) :=
      initialIsInitial.isInitialObj ((evaluation J SSet.{u}).obj m) _
    have : Mono ((initial.to X').app m) := mono_of_isInitial_sSet hInit _
    exact (cofibration_iff _).1 ((modelCategoryQuillen.cofibration_iff _).2 inferInstance)
  have hcY : IsCofibrant Y' := by
    rw [isCofibrant_iff, cofibration_iff, hcof]
    intro m
    have hInit : IsInitial ((⊥_ (J ⥤ SSet.{u})).obj m) :=
      initialIsInitial.isInitialObj ((evaluation J SSet.{u}).obj m) _
    have : Mono ((initial.to Y').app m) := mono_of_isInitial_sSet hInit _
    exact (cofibration_iff _).1 ((modelCategoryQuillen.cofibration_iff _).2 inferInstance)
  have hwf : WeakEquivalence (eqv.inverse.map f) := by
    rw [weakEquivalence_iff, hwe]
    exact fun m ↦ (weakEquivalence_iff _).1 (hf (AsSmall.down.obj m))
  have hmap := q.map_weakEquivalence_of_cofibrant (eqv.inverse.map f)
  have hiso : Arrow.mk ((eqv.functor ⋙ bisimplicialDiagonal).map (eqv.inverse.map f)) ≅
      Arrow.mk (bisimplicialDiagonal.map f) :=
    Arrow.isoMk (bisimplicialDiagonal.mapIso (eqv.counitIso.app X))
      (bisimplicialDiagonal.mapIso (eqv.counitIso.app Y))
      (by
        dsimp
        rw [← bisimplicialDiagonal.map_comp, ← bisimplicialDiagonal.map_comp]
        exact congrArg bisimplicialDiagonal.map (eqv.counitIso.hom.naturality f).symm)
  exact (weakEquivalence_iff _).2
    (((weakEquivalences SSet.{u}).arrow_mk_iso_iff hiso).1 ((weakEquivalence_iff _).1 hmap))

end KanQuillen

end

end HigherToposTheory.WeakExponentialLimit.Dugger
