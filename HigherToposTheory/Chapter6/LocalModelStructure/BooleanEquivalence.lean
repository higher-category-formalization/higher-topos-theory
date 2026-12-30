module

public import HigherToposTheory.Chapter6.LocalModelStructure.BooleanSheaves

import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.AlgebraicTopology.SimplicialSet.RegularEpi
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Local bijections and preservation/reflection of local equivalences

Proves two key theorems using finite-hom comparison for colimit- and finite-limit-preserving
functors and an explicit `ω`-step functorial Kan fibration factorization `arrowHornInf`:

1. **`isLocalEquivalence_of_isLocallyBijective`:** For any small site `(C, J)`, any morphism
   `η : P ⟶ Q` of simplicial presheaves whose degreewise sheafification is an isomorphism is a
   local equivalence. In particular, degreewise sheafification `sToSheafify B P` on a complete
   Boolean algebra `B` is a local equivalence.
2. **`isLocalEquivalence_iff_boolLocSimplicial`:** For any small poset site `(P, K)`, the
   Boolean localization functor `boolLocSimplicial K` preserves and reflects local equivalences.
-/

public section

open CategoryTheory CategoryTheory.Functor Limits Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.LocalModelStructure

noncomputable section

/-! ### Section 1: Finite-hom presheaves, evaluation sheaves, and comparison isomorphisms -/

section HomPresheafComparison

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- General forgetful embedding `SimplicialObject (Sheaf J' (Type u)) ⥤ (Dᵒᵖ ⥤ SSet.{u})`. -/
@[expose] def sShvToPShGen (J' : GrothendieckTopology D) :
    SimplicialObject (Sheaf J' (Type u)) ⥤ (Dᵒᵖ ⥤ SSet.{u}) :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ (Sheaf J' (Type u)) (Dᵒᵖ ⥤ Type u)).obj
      (sheafToPresheaf J' (Type u)) ⋙
    (presheafSSetEquiv D).inverse

/-- Degreewise lift of `Φ : (Cᵒᵖ ⥤ Type u) ⥤ Sheaf J' (Type u)` to simplicial objects. -/
@[expose] def simplicialLift {J' : GrothendieckTopology D}
    (Φ : (Cᵒᵖ ⥤ Type u) ⥤ Sheaf J' (Type u)) :
    (Cᵒᵖ ⥤ SSet.{u}) ⥤ SimplicialObject (Sheaf J' (Type u)) :=
  (presheafSSetEquiv C).functor ⋙
    (Functor.whiskeringRight SimplexCategoryᵒᵖ (Cᵒᵖ ⥤ Type u) (Sheaf J' (Type u))).obj Φ

/-- The presheaf `c ↦ (K ⟶ X(c))` on `C`. -/
@[expose] def homPresheaf (K : SSet.{u}) (X : Cᵒᵖ ⥤ SSet.{u}) : Cᵒᵖ ⥤ Type u where
  obj c := K ⟶ X.obj c
  map g := TypeCat.ofHom fun f ↦ f ≫ X.map g
  map_id _ := by apply ConcreteCategory.hom_ext; intro f; simp
  map_comp _ _ := by apply ConcreteCategory.hom_ext; intro f; simp

/-- Contravariant action of `i : K ⟶ L` on `homPresheaf`. -/
@[expose] def homPresheafMapLeft {K L : SSet.{u}} (i : K ⟶ L) (X : Cᵒᵖ ⥤ SSet.{u}) :
    homPresheaf L X ⟶ homPresheaf K X where
  app _ := TypeCat.ofHom fun f ↦ i ≫ f
  naturality _ _ g := by
    apply ConcreteCategory.hom_ext; intro (f : L ⟶ X.obj _)
    change i ≫ f ≫ X.map g = (i ≫ f) ≫ X.map g
    rw [Category.assoc]

/-- Covariant action of `α : X ⟶ Y` on `homPresheaf`. -/
@[expose] def homPresheafMapRight (K : SSet.{u}) {X Y : Cᵒᵖ ⥤ SSet.{u}} (α : X ⟶ Y) :
    homPresheaf K X ⟶ homPresheaf K Y where
  app c := TypeCat.ofHom fun f ↦ f ≫ α.app c
  naturality _ _ g := by
    apply ConcreteCategory.hom_ext; intro (f : K ⟶ X.obj _)
    change (f ≫ X.map g) ≫ α.app _ = (f ≫ α.app _) ≫ Y.map g
    rw [Category.assoc, α.naturality g, Category.assoc]

/-- `homPresheaf (–) X` as a functor `SSet.{u}ᵒᵖ ⥤ (Cᵒᵖ ⥤ Type u)`. -/
@[expose] def homPresheafContravariant (X : Cᵒᵖ ⥤ SSet.{u}) : SSet.{u}ᵒᵖ ⥤ (Cᵒᵖ ⥤ Type u) where
  obj K := homPresheaf K.unop X
  map i := homPresheafMapLeft i.unop X
  map_id _ := by
    apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro (f : _ ⟶ X.obj _)
    exact Category.id_comp f
  map_comp _ _ := by
    apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro (f : _ ⟶ X.obj _)
    exact Category.assoc _ _ f

/-- For a cocone `c` in `SSet.{u}` that is a colimit, `homPresheafContravariant X` sends `c.op`
to a limit cone in `Cᵒᵖ ⥤ Type u`. -/
def isLimit_homPresheafContravariant_of_isColimit {J : Type*} [Category J]
    {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c) (X : Cᵒᵖ ⥤ SSet.{u}) :
    IsLimit ((homPresheafContravariant X).mapCone c.op) := by
  apply evaluationJointlyReflectsLimits
  intro x
  exact
    { lift := fun s ↦ TypeCat.ofHom fun t ↦
        hc.desc
          { pt := X.obj x
            ι := { app := fun j ↦ s.π.app (op j) t
                   naturality := fun j₁ j₂ u ↦ by
                     have h := ConcreteCategory.congr_hom (s.w u.op) t
                     let a₁ : F.obj j₁ ⟶ X.obj x := s.π.app (op j₁) t
                     let a₂ : F.obj j₂ ⟶ X.obj x := s.π.app (op j₂) t
                     have h' : F.map u ≫ a₂ = a₁ := h
                     change F.map u ≫ a₂ = a₁ ≫ 𝟙 (X.obj x)
                     rw [Category.comp_id]; exact h' } }
      fac := fun s j ↦ by
        apply ConcreteCategory.hom_ext; intro t
        exact hc.fac _ j.unop
      uniq := fun s m hm ↦ by
        apply ConcreteCategory.hom_ext; intro t
        exact hc.hom_ext fun j ↦ by
          have h1 : c.ι.app j ≫ m t = s.π.app (op j) t := ConcreteCategory.congr_hom (hm (op j)) t
          have h2 : c.ι.app j ≫ hc.desc
              { pt := X.obj x
                ι := { app := fun k ↦ s.π.app (op k) t
                       naturality := fun j₁ j₂ u ↦ by
                         have h := ConcreteCategory.congr_hom (s.w u.op) t
                         let a₁ : F.obj j₁ ⟶ X.obj x := s.π.app (op j₁) t
                         let a₂ : F.obj j₂ ⟶ X.obj x := s.π.app (op j₂) t
                         have h' : F.map u ≫ a₂ = a₁ := h
                         change F.map u ≫ a₂ = a₁ ≫ 𝟙 (X.obj x)
                         rw [Category.comp_id]; exact h' } } = s.π.app (op j) t := hc.fac _ j
          exact h1.trans h2.symm }

/-- For any simplicial sheaf `Y` on `(D, J')`, `homPresheaf K ((sShvToPShGen J').obj Y)` is a
`J'`-sheaf. -/
theorem isSheaf_homPresheaf_sShvToPShGen (J' : GrothendieckTopology D) (K : SSet.{u})
    (Y : SimplicialObject (Sheaf J' (Type u))) :
    Presheaf.IsSheaf J' (homPresheaf K ((sShvToPShGen J').obj Y)) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro d S hS x hx
  have hsh (m : SimplexCategoryᵒᵖ) :=
    (isSheaf_iff_isSheaf_of_type J' (Y.obj m).obj).1 (Y.obj m).property S hS
  have hglue (m : SimplexCategoryᵒᵖ) (σ : K.obj m) :
      ∃! t : (Y.obj m).obj.obj (op d),
        ∀ {e : D} (f : e ⟶ d) (hf : S.arrows f),
          (Y.obj m).obj.map f.op t = (x f hf).app m σ := by
    let fam : Presieve.FamilyOfElements (Y.obj m).obj S.arrows :=
      fun {_} f hf ↦ (x f hf).app m σ
    have hcompat : fam.Compatible := fun e₁ e₂ z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm ↦ by
      have h1 := hx g₁ g₂ hf₁ hf₂ hcomm
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 m) σ
    exact hsh m fam hcompat
  let g : K ⟶ ((sShvToPShGen J').obj Y).obj (op d) :=
    { app := fun m ↦ TypeCat.ofHom fun σ ↦ (hglue m σ).choose
      naturality := fun m₁ m₂ θ ↦ by
        apply ConcreteCategory.hom_ext; intro σ
        apply (hsh m₂).isSeparatedFor.ext
        intro e f hf
        have hnatY := ConcreteCategory.congr_hom ((Y.map θ).hom.naturality f.op) (hglue m₁ σ).choose
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnatY
        change (Y.obj m₂).obj.map f.op ((hglue m₂ (K.map θ σ)).choose) =
          (Y.obj m₂).obj.map f.op ((Y.map θ).hom.app (op d) ((hglue m₁ σ).choose))
        rw [(hglue m₂ (K.map θ σ)).choose_spec.1 f hf, ← hnatY,
          (hglue m₁ σ).choose_spec.1 f hf]
        exact ConcreteCategory.congr_hom ((x f hf).naturality θ) σ }
  refine ⟨g, fun {e} f hf ↦ ?_, fun g' hg' ↦ ?_⟩
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro σ
    exact (hglue m σ).choose_spec.1 f hf
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro σ
    apply (hsh m).isSeparatedFor.ext
    intro e f hf
    change (Y.obj m).obj.map f.op (g'.app m σ) = (Y.obj m).obj.map f.op ((hglue m σ).choose)
    rw [(hglue m σ).choose_spec.1 f hf]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hg' f hf) m) σ

/-- The sheaf `d ↦ (K ⟶ Y(d))` associated to `K : SSet.{u}` and a simplicial sheaf `Y`. -/
@[expose] def evalSheaf {J' : GrothendieckTopology D} (K : SSet.{u})
    (Y : SimplicialObject (Sheaf J' (Type u))) : Sheaf J' (Type u) :=
  ⟨homPresheaf K ((sShvToPShGen J').obj Y), isSheaf_homPresheaf_sShvToPShGen J' K Y⟩

/-- Contravariant action of `i : K ⟶ L` on `evalSheaf`. -/
@[expose] def evalSheafMapLeft {J' : GrothendieckTopology D} {K L : SSet.{u}} (i : K ⟶ L)
    (Y : SimplicialObject (Sheaf J' (Type u))) : evalSheaf L Y ⟶ evalSheaf K Y :=
  ⟨homPresheafMapLeft i ((sShvToPShGen J').obj Y)⟩

/-- Covariant action of `α : Y₁ ⟶ Y₂` on `evalSheaf`. -/
@[expose] def evalSheafMapRight {J' : GrothendieckTopology D} (K : SSet.{u})
    {Y₁ Y₂ : SimplicialObject (Sheaf J' (Type u))} (α : Y₁ ⟶ Y₂) :
    evalSheaf K Y₁ ⟶ evalSheaf K Y₂ :=
  ⟨homPresheafMapRight K ((sShvToPShGen J').map α)⟩

/-- `evalSheaf (–) Y` as a functor `SSet.{u}ᵒᵖ ⥤ Sheaf J' (Type u)`. -/
@[expose] def evalSheafContravariant {J' : GrothendieckTopology D}
    (Y : SimplicialObject (Sheaf J' (Type u))) : SSet.{u}ᵒᵖ ⥤ Sheaf J' (Type u) where
  obj K := evalSheaf K.unop Y
  map i := evalSheafMapLeft i.unop Y
  map_id K := Sheaf.hom_ext ((homPresheafContravariant ((sShvToPShGen J').obj Y)).map_id K)
  map_comp i₁ i₂ := Sheaf.hom_ext
    ((homPresheafContravariant ((sShvToPShGen J').obj Y)).map_comp i₁ i₂)

/-- `evalSheafContravariant Y` sends colimit cocones in `SSet.{u}` to limit cones in
`Sheaf J' (Type u)`. -/
def isLimit_evalSheafContravariant_of_isColimit {J' : GrothendieckTopology D}
    {J : Type*} [Category J] {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (Y : SimplicialObject (Sheaf J' (Type u))) :
    IsLimit ((evalSheafContravariant Y).mapCone c.op) :=
  isLimitOfReflects (sheafToPresheaf J' (Type u))
    (isLimit_homPresheafContravariant_of_isColimit hc ((sShvToPShGen J').obj Y))

/-- Evaluation map `homPresheaf K X ⟶ X_m` at a simplex `σ : K.obj m`. -/
@[expose] def homPresheafEval (K : SSet.{u}) (X : Cᵒᵖ ⥤ SSet.{u})
    (m : SimplexCategoryᵒᵖ) (σ : K.obj m) :
    homPresheaf K X ⟶ ((presheafSSetEquiv C).functor.obj X).obj m where
  app _ := TypeCat.ofHom fun f ↦ f.app m σ
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro _; rfl

/-- Canonical comparison morphism `Φ(homPresheaf K X) ⟶ evalSheaf K (simplicialLift Φ X)`,
natural in both `K` and `X`. -/
@[expose] def homPresheafComparison {J' : GrothendieckTopology D}
    (Φ : (Cᵒᵖ ⥤ Type u) ⥤ Sheaf J' (Type u)) (K : SSet.{u}) (X : Cᵒᵖ ⥤ SSet.{u}) :
    Φ.obj (homPresheaf K X) ⟶ evalSheaf K ((simplicialLift Φ).obj X) :=
  ⟨{ app := fun d ↦ TypeCat.ofHom fun t ↦
      { app := fun m ↦ TypeCat.ofHom fun σ ↦
          (Φ.map (homPresheafEval K X m σ)).hom.app d t
        naturality := fun m₁ m₂ θ ↦ by
          apply ConcreteCategory.hom_ext; intro σ
          have hev : homPresheafEval K X m₂ (K.map θ σ) =
              homPresheafEval K X m₁ σ ≫ ((presheafSSetEquiv C).functor.obj X).map θ := by
            apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext; intro f
            exact ConcreteCategory.congr_hom (f.naturality θ) σ
          have h1 := congrArg (fun α ↦ (Φ.map α).hom.app d t) hev
          rw [Φ.map_comp] at h1
          exact h1 }
     naturality := fun d₁ d₂ g ↦ by
      apply ConcreteCategory.hom_ext; intro t
      apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro σ
      exact ConcreteCategory.congr_hom ((Φ.map (homPresheafEval K X m σ)).hom.naturality g) t }⟩

theorem homPresheafComparison_naturality_left {J' : GrothendieckTopology D}
    (Φ : (Cᵒᵖ ⥤ Type u) ⥤ Sheaf J' (Type u)) {K L : SSet.{u}} (i : K ⟶ L)
    (X : Cᵒᵖ ⥤ SSet.{u}) :
    Φ.map (homPresheafMapLeft i X) ≫ homPresheafComparison Φ K X =
      homPresheafComparison Φ L X ≫ evalSheafMapLeft i ((simplicialLift Φ).obj X) := by
  apply Sheaf.hom_ext; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro t
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro σ
  have hev : homPresheafMapLeft i X ≫ homPresheafEval K X m σ =
      homPresheafEval L X m (i.app m σ) := by
    apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext; intro _; rfl
  have h1 := congrArg (fun α ↦ (Φ.map α).hom.app d t) hev
  rw [Φ.map_comp] at h1
  exact h1

theorem homPresheafComparison_naturality_right {J' : GrothendieckTopology D}
    (Φ : (Cᵒᵖ ⥤ Type u) ⥤ Sheaf J' (Type u)) (K : SSet.{u})
    {X Y : Cᵒᵖ ⥤ SSet.{u}} (α : X ⟶ Y) :
    Φ.map (homPresheafMapRight K α) ≫ homPresheafComparison Φ K Y =
      homPresheafComparison Φ K X ≫ evalSheafMapRight K ((simplicialLift Φ).map α) := by
  apply Sheaf.hom_ext; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro t
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro σ
  have hev : homPresheafMapRight K α ≫ homPresheafEval K Y m σ =
      homPresheafEval K X m σ ≫ ((presheafSSetEquiv C).functor.map α).app m := by
    apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext; intro (f : K ⟶ X.obj c); rfl
  have h1 := congrArg (fun β ↦ (Φ.map β).hom.app d t) hev
  rw [Φ.map_comp, Φ.map_comp] at h1
  exact h1

/-- Natural transformation form of `homPresheafComparison Φ (–) X`. -/
def homPresheafComparisonNat {J' : GrothendieckTopology D}
    (Φ : (Cᵒᵖ ⥤ Type u) ⥤ Sheaf J' (Type u)) (X : Cᵒᵖ ⥤ SSet.{u}) :
    homPresheafContravariant X ⋙ Φ ⟶ evalSheafContravariant ((simplicialLift Φ).obj X) where
  app K := homPresheafComparison Φ K.unop X
  naturality _ _ i := homPresheafComparison_naturality_left Φ i.unop X

/-- On a standard simplex `Δ[n]`, `homPresheafComparison` is an isomorphism (by Yoneda). -/
instance isIso_homPresheafComparison_stdSimplex {J' : GrothendieckTopology D}
    (Φ : (Cᵒᵖ ⥤ Type u) ⥤ Sheaf J' (Type u)) (n : ℕ) (X : Cᵒᵖ ⥤ SSet.{u}) :
    IsIso (homPresheafComparison Φ (Δ[n] : SSet.{u}) X) := by
  let id_n : (Δ[n] : SSet.{u}).obj (op ⦋n⦌) := stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)
  let e₁ : homPresheaf (Δ[n] : SSet.{u}) X ≅ ((presheafSSetEquiv C).functor.obj X).obj (op ⦋n⦌) :=
    { hom := homPresheafEval (Δ[n] : SSet.{u}) X (op ⦋n⦌) id_n
      inv := { app := fun c ↦ TypeCat.ofHom fun x ↦ (SSet.yonedaEquiv (X := X.obj c)).symm x
               naturality := fun c₁ c₂ g ↦ by
                 apply ConcreteCategory.hom_ext; intro x
                 apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro σ
                 have hnat := ConcreteCategory.congr_hom
                   ((X.map g).naturality (stdSimplex.objEquiv σ).op) x
                 exact hnat.symm }
      hom_inv_id := by
        apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext; intro (f : Δ[n] ⟶ X.obj c)
        exact (SSet.yonedaEquiv (X := X.obj c)).symm_apply_apply f
      inv_hom_id := by
        apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext; intro x
        exact (SSet.yonedaEquiv (X := X.obj c)).apply_symm_apply x }
  let e₂ : evalSheaf (Δ[n] : SSet.{u}) ((simplicialLift Φ).obj X) ≅
      ((simplicialLift Φ).obj X).obj (op ⦋n⦌) :=
    { hom := ⟨homPresheafEval (Δ[n] : SSet.{u}) ((sShvToPShGen J').obj ((simplicialLift Φ).obj X))
        (op ⦋n⦌) id_n⟩
      inv := ⟨{ app := fun d ↦ TypeCat.ofHom fun x ↦
                  (SSet.yonedaEquiv (X := ((sShvToPShGen J').obj ((simplicialLift Φ).obj X)).obj d)).symm x
                naturality := fun d₁ d₂ g ↦ by
                  apply ConcreteCategory.hom_ext; intro x
                  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro σ
                  exact ConcreteCategory.congr_hom
                    ((((simplicialLift Φ).obj X).map (stdSimplex.objEquiv σ).op).hom.naturality g) x }⟩
      hom_inv_id := by
        apply Sheaf.hom_ext; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
        intro (f : Δ[n] ⟶ ((sShvToPShGen J').obj ((simplicialLift Φ).obj X)).obj d)
        exact (SSet.yonedaEquiv (X := ((sShvToPShGen J').obj ((simplicialLift Φ).obj X)).obj d)).symm_apply_apply f
      inv_hom_id := by
        apply Sheaf.hom_ext; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
        exact (SSet.yonedaEquiv (X := ((sShvToPShGen J').obj ((simplicialLift Φ).obj X)).obj d)).apply_symm_apply x }
  have hcomm : homPresheafComparison Φ (Δ[n] : SSet.{u}) X ≫ e₂.hom = Φ.map e₁.hom := by
    apply Sheaf.hom_ext; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro t
    rfl
  have h1 : IsIso (Φ.map e₁.hom) :=
    ⟨Φ.map e₁.inv, by rw [← Φ.map_comp, e₁.hom_inv_id, Φ.map_id],
      by rw [← Φ.map_comp, e₁.inv_hom_id, Φ.map_id]⟩
  have h2 : IsIso e₂.hom := e₂.isIso_hom
  have hcomp : IsIso (homPresheafComparison Φ (Δ[n] : SSet.{u}) X ≫ e₂.hom) := by
    rw [hcomm]; exact h1
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (homPresheafComparison Φ (Δ[n] : SSet.{u}) X)
    e₂.hom h2 hcomp

/-- Helper: a natural transformation between two limit-preserving functors that is an isomorphism
on every object of a diagram is an isomorphism on the limit object. -/
private theorem isIso_of_natTrans_isLimit {J : Type*} [Category J] {ℰ : Type*} [Category ℰ]
    {F G : J ⥤ ℰ} (τ : F ⟶ G) {cF : Cone F} {cG : Cone G} (hcF : IsLimit cF) (hcG : IsLimit cG)
    (φ : cF.pt ⟶ cG.pt) (hφ : ∀ j, φ ≫ cG.π.app j = cF.π.app j ≫ τ.app j)
    (hτ : ∀ j, IsIso (τ.app j)) : IsIso φ := by
  let ψ : cG.pt ⟶ cF.pt :=
    hcF.lift { pt := cG.pt
               π := { app := fun j ↦ cG.π.app j ≫ inv (τ.app j)
                      naturality := fun j₁ j₂ u ↦ by
                        dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
                        rw [Category.id_comp, IsIso.comp_inv_eq, Category.assoc, Category.assoc,
                          τ.naturality u, IsIso.inv_hom_id_assoc]
                        exact (cG.w u).symm } }
  refine ⟨ψ, hcF.hom_ext fun j ↦ ?_, hcG.hom_ext fun j ↦ ?_⟩
  · rw [Category.assoc, hcF.fac, ← Category.assoc, hφ j, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [Category.assoc, hφ j, ← Category.assoc, hcF.fac, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, Category.id_comp]

/-- For ANY finite simplicial set `K` (`[K.Finite]`) and ANY finite-limit-preserving functor
`Φ : (Cᵒᵖ ⥤ Type u) ⥤ Sheaf J' (Type u)`, `homPresheafComparison Φ K X` is an isomorphism. -/
instance isIso_homPresheafComparison {J' : GrothendieckTopology D}
    (Φ : (Cᵒᵖ ⥤ Type u) ⥤ Sheaf J' (Type u)) [PreservesFiniteLimits Φ]
    (K : SSet.{u}) [K.Finite] (X : Cᵒᵖ ⥤ SSet.{u}) :
    IsIso (homPresheafComparison Φ K X) := by
  have hcoprod : ∀ (α : Type u) [Finite α] (d : α → ℕ),
      IsIso (homPresheafComparison Φ (∐ fun a : α ↦ (Δ[d a] : SSet.{u})) X) := by
    intro α _ d
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    let : PreservesLimitsOfShape (Discrete (Fin n))ᵒᵖ Φ := inferInstance
    let : PreservesLimitsOfShape (Discrete α)ᵒᵖ Φ :=
      preservesLimitsOfShape_of_equiv (Discrete.equivalence e.symm).op Φ
    let F : Discrete α ⥤ SSet.{u} := Discrete.functor fun a ↦ (Δ[d a] : SSet.{u})
    let c : Cocone F := Cofan.mk (∐ fun a : α ↦ (Δ[d a] : SSet.{u})) (Sigma.ι _)
    have hc : IsColimit c := coproductIsCoproduct _
    have hcF : IsLimit ((homPresheafContravariant X ⋙ Φ).mapCone c.op) :=
      isLimitOfPreserves Φ (isLimit_homPresheafContravariant_of_isColimit hc X)
    have hcG : IsLimit ((evalSheafContravariant ((simplicialLift Φ).obj X)).mapCone c.op) :=
      isLimit_evalSheafContravariant_of_isColimit hc ((simplicialLift Φ).obj X)
    exact isIso_of_natTrans_isLimit
      (Functor.whiskerLeft F.op (homPresheafComparisonNat Φ X)) hcF hcG
      (homPresheafComparison Φ (∐ fun a : α ↦ (Δ[d a] : SSet.{u})) X)
      (fun j ↦ (homPresheafComparison_naturality_left Φ (c.ι.app j.unop) X).symm)
      (fun j ↦ isIso_homPresheafComparison_stdSimplex Φ (d j.unop.as) X)
  let Y : SSet.{u} := ∐ fun (s : K.N) ↦ (Δ[s.dim] : SSet.{u})
  let p : Y ⟶ K := Sigma.desc fun s ↦ SSet.yonedaEquiv.symm s.simplex
  have hp : Epi p := by
    simp only [← Subcomplex.range_eq_top_iff, SSet.range_eq_iSup_sigma_ι,
      colimit.ι_desc, Cofan.mk_ι_app, ← N.iSup_subcomplex_eq_top,
      Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply, p]
  have hYfin : Y.Finite := by dsimp only [Y]; infer_instance
  have hPfin : (pullback p p).Finite := inferInstance
  let Z : SSet.{u} := ∐ fun (t : (pullback p p).N) ↦ (Δ[t.dim] : SSet.{u})
  let q : Z ⟶ pullback p p := Sigma.desc fun t ↦ SSet.yonedaEquiv.symm t.simplex
  have hq : Epi q := by
    simp only [← Subcomplex.range_eq_top_iff, SSet.range_eq_iSup_sigma_ι,
      colimit.ι_desc, Cofan.mk_ι_app, ← N.iSup_subcomplex_eq_top,
      Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply, q]
  have : IsRegularEpi p := IsRegularEpiCategory.regularEpiOfEpi p
  let hcoeq0 := isCoequalizerEpiComp ((EffectiveEpi.getStruct p).isColimitCoforkOfIsPullback
    (IsPullback.of_hasPullback p p)) q
  let c : Cofork (q ≫ pullback.fst p p) (q ≫ pullback.snd p p) :=
    Cofork.ofπ p (by rw [Category.assoc, Category.assoc, pullback.condition])
  have hcoeq : IsColimit c :=
    hcoeq0.ofIsoColimit (Cocone.ext (Iso.refl K) fun j ↦ by
      rcases j with (_ | _)
      · change (q ≫ pullback.fst p p ≫ p) ≫ 𝟙 K = (q ≫ pullback.fst p p) ≫ p
        rw [Category.comp_id, Category.assoc]
      · exact Category.comp_id p)
  have hcF : IsLimit ((homPresheafContravariant X ⋙ Φ).mapCone (Cocone.op c)) :=
    isLimitOfPreserves Φ (isLimit_homPresheafContravariant_of_isColimit hcoeq X)
  have hcG : IsLimit ((evalSheafContravariant ((simplicialLift Φ).obj X)).mapCone (Cocone.op c)) :=
    isLimit_evalSheafContravariant_of_isColimit hcoeq ((simplicialLift Φ).obj X)
  refine isIso_of_natTrans_isLimit
    (Functor.whiskerLeft (parallelPair (q ≫ pullback.fst p p) (q ≫ pullback.snd p p)).op
      (homPresheafComparisonNat Φ X))
    hcF hcG (homPresheafComparison Φ K X)
    (fun j ↦ (homPresheafComparison_naturality_left Φ (c.ι.app j.unop) X).symm)
    (fun j ↦ ?_)
  rcases j with ⟨_ | _⟩
  · exact hcoprod (pullback p p).N (fun t ↦ t.dim)
  · exact hcoprod K.N (fun s ↦ s.dim)

/-! ### Section 1b: Lifting-square presheaves and local surjectivity -/

/-- The presheaf of commutative squares `(u : K ⟶ X(c), v : L ⟶ Y(c))` with `i ≫ v = u ≫ f(c)`. -/
@[expose] def sqPresheaf {K L : SSet.{u}} (i : K ⟶ L) {X Y : Cᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) :
    Cᵒᵖ ⥤ Type u where
  obj c := { p : (K ⟶ X.obj c) × (L ⟶ Y.obj c) // i ≫ p.2 = p.1 ≫ f.app c }
  map g := TypeCat.ofHom fun ⟨⟨u, v⟩, h⟩ ↦
    ⟨⟨u ≫ X.map g, v ≫ Y.map g⟩, by
      rw [← Category.assoc, h, Category.assoc, ← f.naturality g, ← Category.assoc]⟩
  map_id _ := by apply ConcreteCategory.hom_ext; intro ⟨⟨_, _⟩, _⟩; apply Subtype.ext; simp
  map_comp _ _ := by apply ConcreteCategory.hom_ext; intro ⟨⟨_, _⟩, _⟩; apply Subtype.ext; simp

/-- First projection `sqPresheaf i f ⟶ homPresheaf K X`. -/
@[expose] def sqPresheafFst {K L : SSet.{u}} (i : K ⟶ L) {X Y : Cᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) :
    sqPresheaf i f ⟶ homPresheaf K X where
  app _ := TypeCat.ofHom fun s ↦ s.1.1
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro _; rfl

/-- Second projection `sqPresheaf i f ⟶ homPresheaf L Y`. -/
@[expose] def sqPresheafSnd {K L : SSet.{u}} (i : K ⟶ L) {X Y : Cᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) :
    sqPresheaf i f ⟶ homPresheaf L Y where
  app _ := TypeCat.ofHom fun s ↦ s.1.2
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro _; rfl

/-- Functoriality of `sqPresheaf i` on arrow morphisms `m : f ⟶ g`. -/
@[expose] def sqPresheafMap {K L : SSet.{u}} (i : K ⟶ L)
    {f g : Arrow (Cᵒᵖ ⥤ SSet.{u})} (m : f ⟶ g) :
    sqPresheaf i f.hom ⟶ sqPresheaf i g.hom where
  app c := TypeCat.ofHom fun ⟨⟨u, v⟩, h⟩ ↦
    ⟨⟨u ≫ m.left.app c, v ≫ m.right.app c⟩, by
      rw [← Category.assoc, h, Category.assoc, ← NatTrans.comp_app, ← m.w, NatTrans.comp_app,
        ← Category.assoc]⟩
  naturality _ _ k := by
    apply ConcreteCategory.hom_ext; intro ⟨⟨u, v⟩, h⟩
    apply Subtype.ext
    ext1
    · change (u ≫ f.left.map k) ≫ m.left.app _ = (u ≫ m.left.app _) ≫ g.left.map k
      rw [Category.assoc, m.left.naturality k, Category.assoc]
    · change (v ≫ f.right.map k) ≫ m.right.app _ = (v ≫ m.right.app _) ≫ g.right.map k
      rw [Category.assoc, m.right.naturality k, Category.assoc]

/-- The canonical lift-to-square map `homPresheaf L X ⟶ sqPresheaf i f`. -/
@[expose] def liftToSq {K L : SSet.{u}} (i : K ⟶ L) {X Y : Cᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) :
    homPresheaf L X ⟶ sqPresheaf i f where
  app c := TypeCat.ofHom fun l ↦ ⟨⟨i ≫ l, l ≫ f.app c⟩, (Category.assoc _ _ _).symm⟩
  naturality _ _ g := by
    apply ConcreteCategory.hom_ext; intro (l : L ⟶ X.obj _); apply Subtype.ext; ext1
    · change i ≫ l ≫ X.map g = (i ≫ l) ≫ X.map g; rw [Category.assoc]
    · change (l ≫ X.map g) ≫ f.app _ = (l ≫ f.app _) ≫ Y.map g
      rw [Category.assoc, f.naturality g, Category.assoc]

/-- `sqPresheaf i f` is the pullback of `homPresheafMapRight K f` and `homPresheafMapLeft i Y`. -/
theorem isPullback_sqPresheaf {K L : SSet.{u}} (i : K ⟶ L) {X Y : Cᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) :
    IsPullback (sqPresheafFst i f) (sqPresheafSnd i f)
      (homPresheafMapRight K f) (homPresheafMapLeft i Y) := by
  have hsq : sqPresheafFst i f ≫ homPresheafMapRight K f =
      sqPresheafSnd i f ≫ homPresheafMapLeft i Y := by
    apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext; intro ⟨⟨u, v⟩, h⟩
    exact h.symm
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hsq) fun s ↦ ?_)
  let lift : s.pt ⟶ sqPresheaf i f :=
    { app := fun c ↦ TypeCat.ofHom fun x ↦
        ⟨⟨s.fst.app c x, s.snd.app c x⟩,
          (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition c) x).symm⟩
      naturality := fun c₁ c₂ g ↦ by
        apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; ext1
        · exact ConcreteCategory.congr_hom (s.fst.naturality g) x
        · exact ConcreteCategory.congr_hom (s.snd.naturality g) x }
  refine ⟨lift, rfl, rfl, fun {m} hm₁ hm₂ ↦ ?_⟩
  apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext; intro x
  apply Subtype.ext; ext1
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ c) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ c) x

/-- Local surjectivity of `liftToSq i f` is equivalent to `generalStrictLiftSieve f i u v ∈ J c`
for every square `(u, v)`. -/
theorem isLocallySurjective_liftToSq_iff (J : GrothendieckTopology C)
    {K L : SSet.{u}} (i : K ⟶ L) {X Y : Cᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) :
    Presheaf.IsLocallySurjective J (liftToSq i f) ↔
      ∀ (c : C) (u : K ⟶ X.obj (op c)) (v : L ⟶ Y.obj (op c)),
        i ≫ v = u ≫ f.app (op c) → generalStrictLiftSieve f i u v ∈ J c := by
  constructor
  · intro h c u v hsq
    have hmem := h.imageSieve_mem (U := c) (⟨⟨u, v⟩, hsq⟩ : (sqPresheaf i f).obj (op c))
    refine J.superset_covering ?_ hmem
    rintro d g ⟨l, hl⟩
    have h1 := congrArg (fun t ↦ t.1.1) hl
    have h2 := congrArg (fun t ↦ t.1.2) hl
    exact ⟨l, h1, h2⟩
  · intro h
    refine ⟨fun {c} ⟨⟨u, v⟩, hsq⟩ ↦ ?_⟩
    refine J.superset_covering ?_ (h c u v hsq)
    rintro d g ⟨l, hl₁, hl₂⟩
    exact ⟨l, Subtype.ext (Prod.ext hl₁ hl₂)⟩

/-- On a simplicial sheaf `Y₁ ⟶ Y₂`, `sqPresheaf i ((sShvToPShGen J').map p)` is a `J'`-sheaf. -/
theorem isSheaf_sqPresheaf_sShvToPShGen (J' : GrothendieckTopology D)
    {K L : SSet.{u}} (i : K ⟶ L) {Y₁ Y₂ : SimplicialObject (Sheaf J' (Type u))} (p : Y₁ ⟶ Y₂) :
    Presheaf.IsSheaf J' (sqPresheaf i ((sShvToPShGen J').map p)) := by
  rw [isSheaf_iff_isSheaf_of_type]
  have hsh₁ := (isSheaf_iff_isSheaf_of_type J' _).1 (isSheaf_homPresheaf_sShvToPShGen J' K Y₁)
  have hsh₂ := (isSheaf_iff_isSheaf_of_type J' _).1 (isSheaf_homPresheaf_sShvToPShGen J' L Y₂)
  have hshK₂ := (isSheaf_iff_isSheaf_of_type J' _).1 (isSheaf_homPresheaf_sShvToPShGen J' K Y₂)
  intro d S hS x hx
  let x₁ : Presieve.FamilyOfElements (homPresheaf K ((sShvToPShGen J').obj Y₁)) S.arrows :=
    fun {_} f hf ↦ (x f hf).1.1
  let x₂ : Presieve.FamilyOfElements (homPresheaf L ((sShvToPShGen J').obj Y₂)) S.arrows :=
    fun {_} f hf ↦ (x f hf).1.2
  have hc₁ : x₁.Compatible := fun _ _ _ g₁ g₂ _ _ hf₁ hf₂ h ↦
    congrArg (fun t ↦ t.1.1) (hx g₁ g₂ hf₁ hf₂ h)
  have hc₂ : x₂.Compatible := fun _ _ _ g₁ g₂ _ _ hf₁ hf₂ h ↦
    congrArg (fun t ↦ t.1.2) (hx g₁ g₂ hf₁ hf₂ h)
  obtain ⟨u, hu, hu_uniq⟩ := hsh₁ S hS x₁ hc₁
  obtain ⟨v, hv, hv_uniq⟩ := hsh₂ S hS x₂ hc₂
  have hsq : i ≫ (v : L ⟶ ((sShvToPShGen J').obj Y₂).obj (op d)) =
      (u : K ⟶ ((sShvToPShGen J').obj Y₁).obj (op d)) ≫ ((sShvToPShGen J').map p).app (op d) := by
    apply (hshK₂ S hS).isSeparatedFor.ext
    intro e f hf
    let u' : K ⟶ ((sShvToPShGen J').obj Y₁).obj (op d) := u
    let v' : L ⟶ ((sShvToPShGen J').obj Y₂).obj (op d) := v
    have hu' : u' ≫ ((sShvToPShGen J').obj Y₁).map f.op = (x f hf).1.1 := hu f hf
    have hv' : v' ≫ ((sShvToPShGen J').obj Y₂).map f.op = (x f hf).1.2 := hv f hf
    change (i ≫ v') ≫ ((sShvToPShGen J').obj Y₂).map f.op =
      (u' ≫ ((sShvToPShGen J').map p).app (op d)) ≫ ((sShvToPShGen J').obj Y₂).map f.op
    rw [Category.assoc, hv', Category.assoc, ← ((sShvToPShGen J').map p).naturality f.op,
      ← Category.assoc, hu']
    exact (x f hf).2
  refine ⟨⟨⟨u, v⟩, hsq⟩, fun {e} f hf ↦ Subtype.ext (Prod.ext (hu f hf) (hv f hf)),
    fun ⟨⟨u', v'⟩, _⟩ h' ↦ Subtype.ext (Prod.ext
      (hu_uniq u' fun _ f hf ↦ congrArg (fun t ↦ t.1.1) (h' f hf))
      (hv_uniq v' fun _ f hf ↦ congrArg (fun t ↦ t.1.2) (h' f hf)))⟩

/-- Sheaf of lifting squares for a morphism `p` in `SimplicialObject (Sheaf J' (Type u))`. -/
@[expose] def evalSqSheaf {J' : GrothendieckTopology D} {K L : SSet.{u}} (i : K ⟶ L)
    {Y₁ Y₂ : SimplicialObject (Sheaf J' (Type u))} (p : Y₁ ⟶ Y₂) : Sheaf J' (Type u) :=
  ⟨sqPresheaf i ((sShvToPShGen J').map p), isSheaf_sqPresheaf_sShvToPShGen J' i p⟩

/-- Lift-to-square map in `Sheaf J' (Type u)`. -/
@[expose] def evalLiftToSq {J' : GrothendieckTopology D} {K L : SSet.{u}} (i : K ⟶ L)
    {Y₁ Y₂ : SimplicialObject (Sheaf J' (Type u))} (p : Y₁ ⟶ Y₂) :
    evalSheaf L Y₁ ⟶ evalSqSheaf i p :=
  ⟨liftToSq i ((sShvToPShGen J').map p)⟩

/-- `evalSqSheaf i p` is a pullback in `Sheaf J' (Type u)`. -/
theorem isPullback_evalSqSheaf {J' : GrothendieckTopology D} {K L : SSet.{u}} (i : K ⟶ L)
    {Y₁ Y₂ : SimplicialObject (Sheaf J' (Type u))} (p : Y₁ ⟶ Y₂) :
    IsPullback
      (⟨sqPresheafFst i ((sShvToPShGen J').map p)⟩ : evalSqSheaf i p ⟶ evalSheaf K Y₁)
      (⟨sqPresheafSnd i ((sShvToPShGen J').map p)⟩ : evalSqSheaf i p ⟶ evalSheaf L Y₂)
      (evalSheafMapRight K p) (evalSheafMapLeft i Y₂) := by
  have hpb := isPullback_sqPresheaf i ((sShvToPShGen J').map p)
  let c : PullbackCone (evalSheafMapRight K p) (evalSheafMapLeft i Y₂) :=
    PullbackCone.mk
      (⟨sqPresheafFst i ((sShvToPShGen J').map p)⟩ : evalSqSheaf i p ⟶ evalSheaf K Y₁)
      (⟨sqPresheafSnd i ((sShvToPShGen J').map p)⟩ : evalSqSheaf i p ⟶ evalSheaf L Y₂)
      (Sheaf.hom_ext hpb.w)
  refine IsPullback.of_isLimit (c := c) (isLimitOfReflects (sheafToPresheaf J' (Type u)) ?_)
  exact
    { lift := fun s ↦
        let l : s.pt ⟶ homPresheaf K ((sShvToPShGen J').obj Y₁) := s.π.app .left
        let r : s.pt ⟶ homPresheaf L ((sShvToPShGen J').obj Y₂) := s.π.app .right
        have hw : l ≫ homPresheafMapRight K ((sShvToPShGen J').map p) =
            r ≫ homPresheafMapLeft i ((sShvToPShGen J').obj Y₂) :=
          (s.w WalkingCospan.Hom.inl).trans (s.w WalkingCospan.Hom.inr).symm
        hpb.lift l r hw
      fac := fun s j ↦ by
        let l : s.pt ⟶ homPresheaf K ((sShvToPShGen J').obj Y₁) := s.π.app .left
        let r : s.pt ⟶ homPresheaf L ((sShvToPShGen J').obj Y₂) := s.π.app .right
        have hw : l ≫ homPresheafMapRight K ((sShvToPShGen J').map p) =
            r ≫ homPresheafMapLeft i ((sShvToPShGen J').obj Y₂) :=
          (s.w WalkingCospan.Hom.inl).trans (s.w WalkingCospan.Hom.inr).symm
        rcases j with (_ | (_ | _))
        · change hpb.lift l r hw ≫ sqPresheafFst i _ ≫ homPresheafMapRight K _ = s.π.app .one
          rw [← Category.assoc, hpb.lift_fst]
          exact s.w WalkingCospan.Hom.inl
        · exact hpb.lift_fst l r hw
        · exact hpb.lift_snd l r hw
      uniq := fun s m hm ↦ by
        let l : s.pt ⟶ homPresheaf K ((sShvToPShGen J').obj Y₁) := s.π.app .left
        let r : s.pt ⟶ homPresheaf L ((sShvToPShGen J').obj Y₂) := s.π.app .right
        have hw : l ≫ homPresheafMapRight K ((sShvToPShGen J').map p) =
            r ≫ homPresheafMapLeft i ((sShvToPShGen J').obj Y₂) :=
          (s.w WalkingCospan.Hom.inl).trans (s.w WalkingCospan.Hom.inr).symm
        have hL : m ≫ sqPresheafFst i ((sShvToPShGen J').map p) = l := hm .left
        have hR : m ≫ sqPresheafSnd i ((sShvToPShGen J').map p) = r := hm .right
        exact hpb.hom_ext
          (hL.trans (hpb.lift_fst l r hw).symm)
          (hR.trans (hpb.lift_snd l r hw).symm) }

/-- For finite `K, L` and finite-limit-preserving `Φ`, `Φ.map (liftToSq i f)` is isomorphic to
`evalLiftToSq i ((simplicialLift Φ).map f)` via `homPresheafComparison Φ L X` and an iso
`Φ.obj (sqPresheaf i f) ≅ evalSqSheaf i ((simplicialLift Φ).map f)`. -/
theorem exists_iso_sqPresheafComparison {J' : GrothendieckTopology D}
    (Φ : (Cᵒᵖ ⥤ Type u) ⥤ Sheaf J' (Type u)) [PreservesFiniteLimits Φ]
    {K L : SSet.{u}} [K.Finite] [L.Finite] (i : K ⟶ L)
    {X Y : Cᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) :
    ∃ e : Φ.obj (sqPresheaf i f) ≅ evalSqSheaf i ((simplicialLift Φ).map f),
      Φ.map (liftToSq i f) ≫ e.hom =
        homPresheafComparison Φ L X ≫ evalLiftToSq i ((simplicialLift Φ).map f) := by
  have hpb₁ := (isPullback_sqPresheaf i f).map Φ
  have hpb₂ := isPullback_evalSqSheaf i ((simplicialLift Φ).map f)
  let τ : cospan (Φ.map (homPresheafMapRight K f)) (Φ.map (homPresheafMapLeft i Y)) ⟶
      cospan (evalSheafMapRight K ((simplicialLift Φ).map f))
        (evalSheafMapLeft i ((simplicialLift Φ).obj Y)) :=
    { app := fun j ↦ match j with
        | .left => homPresheafComparison Φ K X
        | .right => homPresheafComparison Φ L Y
        | .one => homPresheafComparison Φ K Y
      naturality := fun j₁ j₂ u ↦ by
        rcases u with (_ | _ | _)
        · simp
        · exact homPresheafComparison_naturality_right Φ K f
        · exact homPresheafComparison_naturality_left Φ i Y }
  have hτ_iso : ∀ j, IsIso (τ.app j) := fun j ↦ by
    rcases j with (_ | (_ | _)) <;> dsimp only [τ] <;> infer_instance
  let φ : Φ.obj (sqPresheaf i f) ⟶ evalSqSheaf i ((simplicialLift Φ).map f) :=
    hpb₂.lift
      (Φ.map (sqPresheafFst i f) ≫ homPresheafComparison Φ K X)
      (Φ.map (sqPresheafSnd i f) ≫ homPresheafComparison Φ L Y)
      (by
        rw [Category.assoc, ← homPresheafComparison_naturality_right Φ K f,
          Category.assoc, ← homPresheafComparison_naturality_left Φ i Y,
          ← Category.assoc, ← Category.assoc, hpb₁.w])
  have hφ_iso : IsIso φ := isIso_of_natTrans_isLimit τ hpb₁.isLimit hpb₂.isLimit φ
    (fun j ↦ by
      rcases j with (_ | (_ | _))
      · dsimp only [τ]
        change φ ≫ _ ≫ evalSheafMapRight K ((simplicialLift Φ).map f) =
          (Φ.map (sqPresheafFst i f) ≫ Φ.map (homPresheafMapRight K f)) ≫ _
        rw [← Category.assoc, hpb₂.lift_fst, Category.assoc,
          ← homPresheafComparison_naturality_right Φ K f, Category.assoc]
      · change φ ≫ _ = Φ.map (sqPresheafFst i f) ≫ homPresheafComparison Φ K X
        exact hpb₂.lift_fst _ _ _
      · change φ ≫ _ = Φ.map (sqPresheafSnd i f) ≫ homPresheafComparison Φ L Y
        exact hpb₂.lift_snd _ _ _)
    hτ_iso
  refine ⟨asIso φ, hpb₂.hom_ext ?_ ?_⟩
  · rw [asIso_hom, Category.assoc, hpb₂.lift_fst, ← Category.assoc, ← Φ.map_comp]
    have h1 : liftToSq i f ≫ sqPresheafFst i f = homPresheafMapLeft i X := rfl
    rw [h1, homPresheafComparison_naturality_left Φ i X, Category.assoc]
    rfl
  · rw [asIso_hom, Category.assoc, hpb₂.lift_snd, ← Category.assoc, ← Φ.map_comp]
    have h2 : liftToSq i f ≫ sqPresheafSnd i f = homPresheafMapRight L f := rfl
    rw [h2, homPresheafComparison_naturality_right Φ L f, Category.assoc]
    rfl

end HomPresheafComparison

/-! ### Section 2: `presheafTensor` and the `ω`-step functorial Kan fibration replacement `arrowHornInf` -/

section ArrowHornInf

variable {C : Type u} [SmallCategory C]

/-- Index type for all horn inclusions `Λ[n + 1, k] ↪ Δ[n + 1]` lifted to universe `u`. -/
abbrev HornIdx : Type u := ULift.{u} (Σ n : ℕ, Fin (n + 2))

/-- Source `Λ[n + 1, k]` of horn `idx`. -/
abbrev hornSrc (idx : HornIdx.{u}) : SSet.{u} :=
  (SSet.horn (idx.down.1 + 1) idx.down.2 : SSet.{u})

/-- Target `Δ[n + 1]` of horn `idx`. -/
abbrev hornTgt (idx : HornIdx.{u}) : SSet.{u} :=
  (Δ[idx.down.1 + 1] : SSet.{u})

/-- The horn inclusion `Λ[n + 1, k] ↪ Δ[n + 1]`. -/
abbrev hornIncl (idx : HornIdx.{u}) : hornSrc idx ⟶ hornTgt idx :=
  (SSet.horn (idx.down.1 + 1) idx.down.2).ι

instance (idx : HornIdx.{u}) : (hornSrc idx).Finite := by
  dsimp only [hornSrc]; infer_instance

instance (idx : HornIdx.{u}) : (hornTgt idx).Finite := by
  dsimp only [hornTgt]; infer_instance

/-- Pointwise tensor `c ↦ (A(c) × K)` of a presheaf of sets `A` with a simplicial set `K`. -/
@[expose] def presheafTensor (A : Cᵒᵖ ⥤ Type u) (K : SSet.{u}) : Cᵒᵖ ⥤ SSet.{u} where
  obj c :=
    { obj := fun m ↦ A.obj c × K.obj m
      map := fun θ ↦ TypeCat.ofHom fun p ↦ (p.1, K.map θ p.2)
      map_id := fun _ ↦ by apply ConcreteCategory.hom_ext; intro ⟨_, _⟩; simp
      map_comp := fun _ _ ↦ by apply ConcreteCategory.hom_ext; intro ⟨_, _⟩; simp }
  map g :=
    { app := fun _ ↦ TypeCat.ofHom fun p ↦ (A.map g p.1, p.2)
      naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro ⟨_, _⟩; rfl }
  map_id _ := by apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro ⟨_, _⟩; simp
  map_comp _ _ := by apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro ⟨_, _⟩; simp

/-- Action of `a : A ⟶ A'` on `presheafTensor`. -/
@[expose] def presheafTensorMapLeft {A A' : Cᵒᵖ ⥤ Type u} (a : A ⟶ A') (K : SSet.{u}) :
    presheafTensor A K ⟶ presheafTensor A' K where
  app c :=
    { app := fun _ ↦ TypeCat.ofHom fun p ↦ (a.app c p.1, p.2)
      naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro ⟨_, _⟩; rfl }
  naturality _ _ g := by
    apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro ⟨x, σ⟩
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (a.naturality g) x
    · rfl

/-- Action of `i : K ⟶ L` on `presheafTensor`. -/
@[expose] def presheafTensorMapRight (A : Cᵒᵖ ⥤ Type u) {K L : SSet.{u}} (i : K ⟶ L) :
    presheafTensor A K ⟶ presheafTensor A L where
  app _ :=
    { app := fun m ↦ TypeCat.ofHom fun p ↦ (p.1, i.app m p.2)
      naturality := fun _ _ θ ↦ by
        apply ConcreteCategory.hom_ext; intro ⟨x, σ⟩
        apply Prod.ext
        · rfl
        · exact ConcreteCategory.congr_hom (i.naturality θ) σ }
  naturality _ _ _ := by apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro ⟨_, _⟩; rfl

/-- At each object `c : Cᵒᵖ`, `(presheafTensor A K).obj c` is the coproduct `∐ (a : A.obj c), K`. -/
def isColimit_presheafTensor_obj (A : Cᵒᵖ ⥤ Type u) (K : SSet.{u}) (c : Cᵒᵖ) :
    IsColimit (Cofan.mk ((presheafTensor A K).obj c) fun a : A.obj c ↦
      ({ app := fun _ ↦ TypeCat.ofHom fun σ ↦ (a, σ)
         naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl } :
        K ⟶ (presheafTensor A K).obj c)) :=
  Cofan.IsColimit.mk _
    (fun s ↦
      { app := fun m ↦ TypeCat.ofHom fun p ↦ (s.inj p.1).app m p.2
        naturality := fun _ _ θ ↦ by
          apply ConcreteCategory.hom_ext; intro ⟨a, σ⟩
          exact ConcreteCategory.congr_hom ((s.inj a).naturality θ) σ })
    (fun s a ↦ by apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro _; rfl)
    (fun s m hm ↦ by
      apply NatTrans.ext; funext deg; apply ConcreteCategory.hom_ext; intro ⟨a, σ⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm a) deg) σ)

/-- In each simplicial degree `m`, `((presheafSSetEquiv C).functor.obj (presheafTensor A K)).obj m`
is the coproduct `∐ (σ : K.obj m), A`. -/
def isColimit_presheafTensor_deg (A : Cᵒᵖ ⥤ Type u) (K : SSet.{u}) (m : SimplexCategoryᵒᵖ) :
    IsColimit (Cofan.mk (((presheafSSetEquiv C).functor.obj (presheafTensor A K)).obj m)
      fun σ : K.obj m ↦
        ({ app := fun _ ↦ TypeCat.ofHom fun a ↦ (a, σ)
           naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl } :
          A ⟶ ((presheafSSetEquiv C).functor.obj (presheafTensor A K)).obj m)) :=
  Cofan.IsColimit.mk _
    (fun s ↦
      { app := fun c ↦ TypeCat.ofHom fun p ↦ (s.inj p.2).app c p.1
        naturality := fun _ _ g ↦ by
          apply ConcreteCategory.hom_ext; intro ⟨a, σ⟩
          exact ConcreteCategory.congr_hom ((s.inj σ).naturality g) a })
    (fun s σ ↦ by apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro _; rfl)
    (fun s m' hm' ↦ by
      apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext; intro ⟨a, σ⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm' σ) c) a)

/-- Helper: construct a `Cocone (Discrete.functor F ⋙ G)` from a family of morphisms. -/
private abbrev discreteCompCocone {α : Type*} {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {F : α → 𝒞} (G : 𝒞 ⥤ 𝒟) (pt : 𝒟) (f : ∀ a : α, G.obj (F a) ⟶ pt) :
    Cocone (Discrete.functor F ⋙ G) where
  pt := pt
  ι :=
    { app := fun a ↦ f a.as
      naturality := fun a₁ a₂ h ↦ by
        rcases a₁ with ⟨a₁⟩; rcases a₂ with ⟨a₂⟩
        have heq : a₁ = a₂ := Discrete.eq_of_hom h
        subst heq
        have hh : h = 𝟙 _ := Subsingleton.elim _ _
        subst hh
        simp }

/-- Any colimit-preserving functor `Φ : (Cᵒᵖ ⥤ Type u) ⥤ Sheaf J' (Type u)` sends
`presheafTensorMapLeft a K` to an isomorphism whenever `Φ.map a` is an isomorphism. -/
theorem isIso_simplicialLift_presheafTensorMapLeft {D : Type u} [SmallCategory D]
    {J' : GrothendieckTopology D} (Φ : (Cᵒᵖ ⥤ Type u) ⥤ Sheaf J' (Type u)) [PreservesColimits Φ]
    {A A' : Cᵒᵖ ⥤ Type u} (a : A ⟶ A') (ha : IsIso (Φ.map a)) (K : SSet.{u}) :
    IsIso ((simplicialLift Φ).map (presheafTensorMapLeft a K)) := by
  have hdeg (m : SimplexCategoryᵒᵖ) :
      IsIso (((simplicialLift Φ).map (presheafTensorMapLeft a K)).app m) := by
    let hc₁ := isColimitOfPreserves Φ (isColimit_presheafTensor_deg A K m)
    let hc₂ := isColimitOfPreserves Φ (isColimit_presheafTensor_deg A' K m)
    let f : Φ.obj (((presheafSSetEquiv C).functor.obj (presheafTensor A K)).obj m) ⟶
        Φ.obj (((presheafSSetEquiv C).functor.obj (presheafTensor A' K)).obj m) :=
      ((simplicialLift Φ).map (presheafTensorMapLeft a K)).app m
    let ιA (σ : K.obj m) : A ⟶ ((presheafSSetEquiv C).functor.obj (presheafTensor A K)).obj m :=
      { app := fun _ ↦ TypeCat.ofHom fun x ↦ (x, σ)
        naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
    let ιA' (σ : K.obj m) : A' ⟶ ((presheafSSetEquiv C).functor.obj (presheafTensor A' K)).obj m :=
      { app := fun _ ↦ TypeCat.ofHom fun x ↦ (x, σ)
        naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
    let coc : Cocone (Discrete.functor (fun _ : K.obj m ↦ A') ⋙ Φ) :=
      discreteCompCocone Φ _ fun σ : K.obj m ↦ inv (Φ.map a) ≫ Φ.map (ιA σ)
    let g := hc₂.desc coc
    have hcomm (σ : K.obj m) : Φ.map (ιA σ) ≫ f = Φ.map a ≫ Φ.map (ιA' σ) := by
      change Φ.map (ιA σ) ≫ Φ.map _ = Φ.map a ≫ Φ.map (ιA' σ)
      rw [← Φ.map_comp, ← Φ.map_comp]
      congr 1
    refine ⟨g, hc₁.hom_ext fun ⟨σ⟩ ↦ ?_, hc₂.hom_ext fun ⟨σ⟩ ↦ ?_⟩
    · change Φ.map (ιA σ) ≫ f ≫ g = Φ.map (ιA σ) ≫ 𝟙 _
      rw [← Category.assoc, hcomm σ, Category.assoc]
      have hfac : Φ.map (ιA' σ) ≫ g = inv (Φ.map a) ≫ Φ.map (ιA σ) := hc₂.fac coc ⟨σ⟩
      rw [hfac, IsIso.hom_inv_id_assoc, Category.comp_id]
    · change Φ.map (ιA' σ) ≫ g ≫ f = Φ.map (ιA' σ) ≫ 𝟙 _
      rw [← Category.assoc]
      have hfac : Φ.map (ιA' σ) ≫ g = inv (Φ.map a) ≫ Φ.map (ιA σ) := hc₂.fac coc ⟨σ⟩
      rw [hfac, Category.assoc, hcomm σ, IsIso.inv_hom_id_assoc, Category.comp_id]
  exact NatIso.isIso_of_isIso_app _

/-- Evaluation map `presheafTensor (sqPresheaf i f) K ⟶ X` (first component). -/
@[expose] def sqTensorEvalLeft {K L : SSet.{u}} (i : K ⟶ L) {X Y : Cᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) :
    presheafTensor (sqPresheaf i f) K ⟶ X where
  app c :=
    { app := fun m ↦ TypeCat.ofHom fun ⟨s, σ⟩ ↦ s.1.1.app m σ
      naturality := fun _ _ θ ↦ by
        apply ConcreteCategory.hom_ext; intro ⟨s, σ⟩
        exact ConcreteCategory.congr_hom (s.1.1.naturality θ) σ }
  naturality _ _ g := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro ⟨s, σ⟩
    rfl

/-- Evaluation map `presheafTensor (sqPresheaf i f) L ⟶ Y` (second component). -/
@[expose] def sqTensorEvalRight {K L : SSet.{u}} (i : K ⟶ L) {X Y : Cᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) :
    presheafTensor (sqPresheaf i f) L ⟶ Y where
  app c :=
    { app := fun m ↦ TypeCat.ofHom fun ⟨s, σ⟩ ↦ s.1.2.app m σ
      naturality := fun _ _ θ ↦ by
        apply ConcreteCategory.hom_ext; intro ⟨s, σ⟩
        exact ConcreteCategory.congr_hom (s.1.2.naturality θ) σ }
  naturality _ _ g := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro ⟨s, σ⟩
    rfl

theorem sqTensorEval_comm {K L : SSet.{u}} (i : K ⟶ L) {X Y : Cᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) :
    presheafTensorMapRight (sqPresheaf i f) i ≫ sqTensorEvalRight i f =
      sqTensorEvalLeft i f ≫ f := by
  apply NatTrans.ext; funext c; apply NatTrans.ext; funext m
  apply ConcreteCategory.hom_ext; intro ⟨s, σ⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app s.2 m) σ

/-- Source coproduct for one step of `arrowHornStep`. -/
abbrev arrowHornSrc (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) : Cᵒᵖ ⥤ SSet.{u} :=
  ∐ fun idx : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl idx) f.hom) (hornSrc idx)

/-- Target coproduct for one step of `arrowHornStep`. -/
abbrev arrowHornTgt (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) : Cᵒᵖ ⥤ SSet.{u} :=
  ∐ fun idx : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl idx) f.hom) (hornTgt idx)

/-- Coproduct of horn inclusions for `arrowHornStep f`. -/
abbrev arrowHornIncl (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) : arrowHornSrc f ⟶ arrowHornTgt f :=
  Limits.Sigma.map fun idx ↦ presheafTensorMapRight _ (hornIncl idx)

/-- Evaluation map `arrowHornSrc f ⟶ f.left`. -/
abbrev arrowHornEvLeft (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) : arrowHornSrc f ⟶ f.left :=
  Limits.Sigma.desc fun idx ↦ sqTensorEvalLeft (hornIncl idx) f.hom

/-- Evaluation map `arrowHornTgt f ⟶ f.right`. -/
abbrev arrowHornEvRight (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) : arrowHornTgt f ⟶ f.right :=
  Limits.Sigma.desc fun idx ↦ sqTensorEvalRight (hornIncl idx) f.hom

theorem arrowHornEv_comm (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) :
    arrowHornIncl f ≫ arrowHornEvRight f = arrowHornEvLeft f ≫ f.hom := by
  apply Limits.Sigma.hom_ext; intro idx
  change Limits.Sigma.ι _ idx ≫ Limits.Sigma.map _ ≫ Limits.Sigma.desc _ =
    Limits.Sigma.ι _ idx ≫ Limits.Sigma.desc _ ≫ f.hom
  rw [Limits.Sigma.ι_map_assoc, colimit.ι_desc, Cofan.mk_ι_app, colimit.ι_desc_assoc,
    Cofan.mk_ι_app]
  exact sqTensorEval_comm (hornIncl idx) f.hom

/-- One-step horn-filling pushout object for `f : Arrow (Cᵒᵖ ⥤ SSet.{u})`. -/
abbrev arrowHornStepObj (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) : Cᵒᵖ ⥤ SSet.{u} :=
  pushout (arrowHornIncl f) (arrowHornEvLeft f)

/-- Inclusion `f.left ⟶ arrowHornStepObj f`. -/
abbrev arrowHornStepInl (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) : f.left ⟶ arrowHornStepObj f :=
  pushout.inr (arrowHornIncl f) (arrowHornEvLeft f)

/-- Induced projection `arrowHornStepObj f ⟶ f.right`. -/
abbrev arrowHornStepProj (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) : arrowHornStepObj f ⟶ f.right :=
  pushout.desc (arrowHornEvRight f) f.hom (arrowHornEv_comm f)

theorem arrowHornStep_fac (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) :
    arrowHornStepInl f ≫ arrowHornStepProj f = f.hom :=
  pushout.inr_desc _ _ _

/-- Action of an arrow morphism `m : f ⟶ g` on `arrowHornStepObj`. -/
abbrev arrowHornStepMap {f g : Arrow (Cᵒᵖ ⥤ SSet.{u})} (m : f ⟶ g) :
    arrowHornStepObj f ⟶ arrowHornStepObj g :=
  pushout.map (arrowHornIncl f) (arrowHornEvLeft f) (arrowHornIncl g) (arrowHornEvLeft g)
    (Limits.Sigma.map fun idx ↦ presheafTensorMapLeft (sqPresheafMap (hornIncl idx) m) (hornTgt idx))
    m.left
    (Limits.Sigma.map fun idx ↦ presheafTensorMapLeft (sqPresheafMap (hornIncl idx) m) (hornSrc idx))
    (by
      apply Limits.Sigma.hom_ext; intro idx
      rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map,
        ← Category.assoc, ← Category.assoc]
      have hcomm : presheafTensorMapRight (sqPresheaf (hornIncl idx) f.hom) (hornIncl idx) ≫
          presheafTensorMapLeft (sqPresheafMap (hornIncl idx) m) (hornTgt idx) =
          presheafTensorMapLeft (sqPresheafMap (hornIncl idx) m) (hornSrc idx) ≫
          presheafTensorMapRight (sqPresheaf (hornIncl idx) g.hom) (hornIncl idx) := by
        apply NatTrans.ext; funext _; apply NatTrans.ext; funext _
        apply ConcreteCategory.hom_ext; intro ⟨_, _⟩; rfl
      rw [hcomm])
    (by
      apply Limits.Sigma.hom_ext; intro idx
      rw [Limits.Sigma.ι_map_assoc, colimit.ι_desc, Cofan.mk_ι_app, colimit.ι_desc_assoc,
        Cofan.mk_ι_app]
      apply NatTrans.ext; funext c; apply NatTrans.ext; funext deg
      apply ConcreteCategory.hom_ext; intro ⟨s, σ⟩
      rfl)

theorem arrowHornStepMap_inl {f g : Arrow (Cᵒᵖ ⥤ SSet.{u})} (m : f ⟶ g) :
    arrowHornStepInl f ≫ arrowHornStepMap m = m.left ≫ arrowHornStepInl g :=
  pushout.inr_desc _ _ _

theorem arrowHornStepMap_proj {f g : Arrow (Cᵒᵖ ⥤ SSet.{u})} (m : f ⟶ g) :
    arrowHornStepMap m ≫ arrowHornStepProj g = arrowHornStepProj f ≫ m.right := by
  apply pushout.hom_ext
  · rw [pushout.inl_desc_assoc, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc]
    apply Limits.Sigma.hom_ext; intro idx
    change Limits.Sigma.ι _ idx ≫ Limits.Sigma.map _ ≫ Limits.Sigma.desc _ =
      Limits.Sigma.ι _ idx ≫ Limits.Sigma.desc _ ≫ m.right
    rw [Limits.Sigma.ι_map_assoc, colimit.ι_desc, Cofan.mk_ι_app, colimit.ι_desc_assoc,
      Cofan.mk_ι_app]
    apply NatTrans.ext; funext c; apply NatTrans.ext; funext deg
    apply ConcreteCategory.hom_ext; intro ⟨s, σ⟩
    rfl
  · rw [← Category.assoc, arrowHornStepMap_inl, Category.assoc, arrowHornStep_fac,
      pushout.inr_desc_assoc, m.w]

/-- One-step horn-filling endofunctor on `Arrow (Cᵒᵖ ⥤ SSet.{u})`. -/
@[expose] def arrowHornStepFun : Arrow (Cᵒᵖ ⥤ SSet.{u}) ⥤ Arrow (Cᵒᵖ ⥤ SSet.{u}) where
  obj f := Arrow.mk (arrowHornStepProj f)
  map m := Arrow.homMk (arrowHornStepMap m) m.right (arrowHornStepMap_proj m)
  map_id f := by
    apply Arrow.hom_ext
    · apply pushout.hom_ext
      · change pushout.inl _ _ ≫ pushout.desc _ _ _ = pushout.inl _ _ ≫ 𝟙 _
        rw [pushout.inl_desc]
        have hid : (Limits.Sigma.map fun idx : HornIdx.{u} ↦
            presheafTensorMapLeft (sqPresheafMap (hornIncl idx) (𝟙 f)) (hornTgt idx)) =
            𝟙 (arrowHornTgt f) := by
          apply Limits.Sigma.hom_ext; intro idx
          rw [Limits.Sigma.ι_map, Category.comp_id]
          have h1 : presheafTensorMapLeft (sqPresheafMap (hornIncl idx) (𝟙 f)) (hornTgt idx) = 𝟙 _ := by
            apply NatTrans.ext; funext _; apply NatTrans.ext; funext _
            apply ConcreteCategory.hom_ext; intro ⟨⟨⟨u, v⟩, _⟩, _⟩
            apply Prod.ext
            · apply Subtype.ext; apply Prod.ext
              · exact Category.comp_id u
              · exact Category.comp_id v
            · rfl
          rw [h1, Category.id_comp]
        rw [hid, Category.id_comp, Category.comp_id]
      · change pushout.inr _ _ ≫ pushout.desc _ _ _ = pushout.inr _ _ ≫ 𝟙 _
        rw [pushout.inr_desc]
        change 𝟙 f.left ≫ pushout.inr _ _ = pushout.inr _ _ ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
    · rfl
  map_comp m₁ m₂ := by
    apply Arrow.hom_ext
    · apply pushout.hom_ext
      · change pushout.inl _ _ ≫ pushout.desc _ _ _ =
          pushout.inl _ _ ≫ pushout.desc _ _ _ ≫ pushout.desc _ _ _
        rw [pushout.inl_desc, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc,
          ← Category.assoc]
        congr 1
        apply Limits.Sigma.hom_ext; intro idx
        rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map, Limits.Sigma.ι_map, ← Category.assoc]
        congr 1
      · change pushout.inr _ _ ≫ pushout.desc _ _ _ =
          pushout.inr _ _ ≫ pushout.desc _ _ _ ≫ pushout.desc _ _ _
        rw [pushout.inr_desc, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc,
          ← Category.assoc]
        rfl
    · rfl

/-- At every `c : Cᵒᵖ`, `(arrowHornStepInl f).app c` is anodyne (`SSet.anodyneExtensions`). -/
theorem anodyne_arrowHornStepInl (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) (c : Cᵒᵖ) :
    anodyneExtensions ((arrowHornStepInl f).app c) := by
  rw [anodyneExtensions_eq_llp_rlp]
  intro E D p hp
  have hpush : IsPushout ((arrowHornIncl f).app c) ((arrowHornEvLeft f).app c)
      ((pushout.inl (arrowHornIncl f) (arrowHornEvLeft f)).app c) ((arrowHornStepInl f).app c) :=
    (IsPushout.of_hasPushout (arrowHornIncl f) (arrowHornEvLeft f)).map ((evaluation _ _).obj c)
  -- Show `(arrowHornIncl f).app c` has LLP against `p`
  have hincl : HasLiftingProperty ((arrowHornIncl f).app c) p := by
    refine ⟨fun {u v} hsq ↦ ⟨?_⟩⟩
    -- Work directly via `Limits.Sigma.ι` evaluated at `c`
    have hlift_idx (idx : HornIdx.{u}) :
        HasLiftingProperty ((presheafTensorMapRight (sqPresheaf (hornIncl idx) f.hom)
          (hornIncl idx)).app c) p := by
      refine ⟨fun {u₀ v₀} hsq₀ ↦ ⟨?_⟩⟩
      let hcS := isColimit_presheafTensor_obj (sqPresheaf (hornIncl idx) f.hom) (hornSrc idx) c
      let hcT := isColimit_presheafTensor_obj (sqPresheaf (hornIncl idx) f.hom) (hornTgt idx) c
      let ιS (s : (sqPresheaf (hornIncl idx) f.hom).obj c) :
          hornSrc idx ⟶ (presheafTensor (sqPresheaf (hornIncl idx) f.hom) (hornSrc idx)).obj c :=
        { app := fun _ ↦ TypeCat.ofHom fun σ ↦ (s, σ)
          naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
      let ιT (s : (sqPresheaf (hornIncl idx) f.hom).obj c) :
          hornTgt idx ⟶ (presheafTensor (sqPresheaf (hornIncl idx) f.hom) (hornTgt idx)).obj c :=
        { app := fun _ ↦ TypeCat.ofHom fun σ ↦ (s, σ)
          naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
      have hhorn (s : (sqPresheaf (hornIncl idx) f.hom).obj c) :
          ∃ l : hornTgt idx ⟶ E, hornIncl idx ≫ l = ιS s ≫ u₀ ∧ l ≫ p = ιT s ≫ v₀ := by
        have hlp : HasLiftingProperty (hornIncl idx) p :=
          hp _ (SSet.modelCategoryQuillen.horn_ι_mem_J (idx.down.1 + 1) idx.down.2)
        have hcsq : CommSq (ιS s ≫ u₀) (hornIncl idx) p (ιT s ≫ v₀) := by
          refine ⟨?_⟩
          rw [Category.assoc, hsq₀.w, ← Category.assoc]
          rfl
        exact ⟨hcsq.lift, hcsq.fac_left, hcsq.fac_right⟩
      let ell : (presheafTensor (sqPresheaf (hornIncl idx) f.hom) (hornTgt idx)).obj c ⟶ E :=
        hcT.desc (Cofan.mk E fun s ↦ (hhorn s).choose)
      refine ⟨⟨ell, hcS.hom_ext fun ⟨s⟩ ↦ ?_, hcT.hom_ext fun ⟨s⟩ ↦ ?_⟩⟩
      · have hfac : ιS s ≫ (presheafTensorMapRight _ (hornIncl idx)).app c = hornIncl idx ≫ ιT s := rfl
        change ιS s ≫ (presheafTensorMapRight _ (hornIncl idx)).app c ≫ ell = ιS s ≫ u₀
        rw [← Category.assoc, hfac, Category.assoc]
        have hfacT : ιT s ≫ ell = (hhorn s).choose := hcT.fac (Cofan.mk E fun t ↦ (hhorn t).choose) ⟨s⟩
        rw [hfacT]
        exact (hhorn s).choose_spec.1
      · change ιT s ≫ ell ≫ p = ιT s ≫ v₀
        rw [← Category.assoc]
        have hfacT : ιT s ≫ ell = (hhorn s).choose := hcT.fac (Cofan.mk E fun t ↦ (hhorn t).choose) ⟨s⟩
        rw [hfacT]
        exact (hhorn s).choose_spec.2
    have hcopS : IsColimit (((evaluation _ _).obj c).mapCocone
        (Cofan.mk (arrowHornSrc f) (Limits.Sigma.ι _))) :=
      isColimitOfPreserves ((evaluation _ _).obj c) (coproductIsCoproduct _)
    have hcopT : IsColimit (((evaluation _ _).obj c).mapCocone
        (Cofan.mk (arrowHornTgt f) (Limits.Sigma.ι _))) :=
      isColimitOfPreserves ((evaluation _ _).obj c) (coproductIsCoproduct _)
    have hsq_idx (idx : HornIdx.{u}) :
        CommSq ((Limits.Sigma.ι (fun j : HornIdx.{u} ↦
            presheafTensor (sqPresheaf (hornIncl j) f.hom) (hornSrc j)) idx).app c ≫ u)
          ((presheafTensorMapRight (sqPresheaf (hornIncl idx) f.hom) (hornIncl idx)).app c)
          p ((Limits.Sigma.ι (fun j : HornIdx.{u} ↦
            presheafTensor (sqPresheaf (hornIncl j) f.hom) (hornTgt j)) idx).app c ≫ v) := by
      refine ⟨?_⟩
      rw [Category.assoc, hsq.w, ← Category.assoc]
      have h1 := NatTrans.congr_app
        (Limits.Sigma.ι_map (fun j : HornIdx.{u} ↦
          presheafTensorMapRight (sqPresheaf (hornIncl j) f.hom) (hornIncl j)) idx) c
      exact congrArg (· ≫ v) h1
    let cocE : Cocone (Discrete.functor (fun idx : HornIdx.{u} ↦
        presheafTensor (sqPresheaf (hornIncl idx) f.hom) (hornTgt idx)) ⋙ (evaluation _ _).obj c) :=
      discreteCompCocone ((evaluation _ _).obj c) E fun idx ↦ (hsq_idx idx).lift
    let ell : (arrowHornTgt f).obj c ⟶ E := hcopT.desc cocE
    refine ⟨⟨ell, hcopS.hom_ext fun ⟨idx⟩ ↦ ?_, hcopT.hom_ext fun ⟨idx⟩ ↦ ?_⟩⟩
    · have h1 := NatTrans.congr_app
        (Limits.Sigma.ι_map (fun j : HornIdx.{u} ↦
          presheafTensorMapRight (sqPresheaf (hornIncl j) f.hom) (hornIncl j)) idx) c
      change (Limits.Sigma.ι (fun j : HornIdx.{u} ↦
        presheafTensor (sqPresheaf (hornIncl j) f.hom) (hornSrc j)) idx).app c ≫
        (arrowHornIncl f).app c ≫ ell = _
      rw [← Category.assoc]
      have h1' : (Limits.Sigma.ι (fun j : HornIdx.{u} ↦
          presheafTensor (sqPresheaf (hornIncl j) f.hom) (hornSrc j)) idx).app c ≫
          (arrowHornIncl f).app c =
          (presheafTensorMapRight (sqPresheaf (hornIncl idx) f.hom) (hornIncl idx)).app c ≫
          (Limits.Sigma.ι (fun j : HornIdx.{u} ↦
            presheafTensor (sqPresheaf (hornIncl j) f.hom) (hornTgt j)) idx).app c := h1
      rw [h1', Category.assoc]
      have hfac : (Limits.Sigma.ι (fun j : HornIdx.{u} ↦
          presheafTensor (sqPresheaf (hornIncl j) f.hom) (hornTgt j)) idx).app c ≫ ell =
          (hsq_idx idx).lift := hcopT.fac cocE ⟨idx⟩
      rw [hfac, (hsq_idx idx).fac_left]; rfl
    · change (Limits.Sigma.ι (fun j : HornIdx.{u} ↦
        presheafTensor (sqPresheaf (hornIncl j) f.hom) (hornTgt j)) idx).app c ≫ ell ≫ p = _
      rw [← Category.assoc]
      have hfac : (Limits.Sigma.ι (fun j : HornIdx.{u} ↦
          presheafTensor (sqPresheaf (hornIncl j) f.hom) (hornTgt j)) idx).app c ≫ ell =
          (hsq_idx idx).lift := hcopT.fac cocE ⟨idx⟩
      rw [hfac, (hsq_idx idx).fac_right]; rfl
  refine ⟨fun {u v} hsq ↦ ⟨?_⟩⟩
  have hcsq : CommSq ((arrowHornEvLeft f).app c ≫ u) ((arrowHornIncl f).app c) p
      ((pushout.inl (arrowHornIncl f) (arrowHornEvLeft f)).app c ≫ v) := by
    refine ⟨?_⟩
    rw [Category.assoc, hsq.w, ← Category.assoc, ← hpush.w, Category.assoc]
  let ell : (arrowHornStepObj f).obj c ⟶ E :=
    hpush.desc hcsq.lift u hcsq.fac_left
  refine ⟨⟨ell, hpush.inr_desc _ _ _, hpush.hom_ext ?_ ?_⟩⟩
  · rw [hpush.inl_desc_assoc, hcsq.fac_right]
  · rw [hpush.inr_desc_assoc, hsq.w]

/-- Elementary `ℕ`-sequence morphisms `X m ⟶ X (m + d)` by recursion on `d`. -/
@[expose] def seqStep {ℰ : Type*} [Category ℰ] (X : ℕ → ℰ) (s : ∀ r, X r ⟶ X (r + 1))
    (m : ℕ) (d : ℕ) : X m ⟶ X (m + d) :=
  match d with
  | 0 => 𝟙 (X m)
  | d + 1 => seqStep X s m d ≫ s (m + d)

/-- Morphism `X m ⟶ X n` for any `m ≤ n` along a sequence `s : ∀ r, X r ⟶ X (r + 1)`. -/
@[expose] def seqMap {ℰ : Type*} [Category ℰ] (X : ℕ → ℰ) (s : ∀ r, X r ⟶ X (r + 1))
    {m n : ℕ} (h : m ≤ n) : X m ⟶ X n :=
  seqStep X s m (n - m) ≫ eqToHom (congrArg X (Nat.add_sub_of_le h))

theorem seqMap_refl {ℰ : Type*} [Category ℰ] (X : ℕ → ℰ) (s : ∀ r, X r ⟶ X (r + 1))
    (m : ℕ) : seqMap X s (le_refl m) = 𝟙 (X m) := by
  unfold seqMap
  have h : ∀ (d : ℕ) (hd : d = 0) (heq : m + d = m),
      seqStep X s m d ≫ eqToHom (congrArg X heq) = 𝟙 (X m) := by
    rintro _ rfl _; exact Category.id_comp _
  exact h (m - m) (Nat.sub_self m) (Nat.add_sub_of_le (le_refl m))

theorem seqMap_succ {ℰ : Type*} [Category ℰ] (X : ℕ → ℰ) (s : ∀ r, X r ⟶ X (r + 1))
    {m n : ℕ} (h : m ≤ n) : seqMap X s (Nat.le_succ_of_le h) = seqMap X s h ≫ s n := by
  unfold seqMap
  have hsub : n + 1 - m = (n - m) + 1 := Nat.sub_add_comm h
  have h1 : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (heq₁ : m + d₁ = n + 1) (heq₂ : m + d₂ = n + 1),
      seqStep X s m d₁ ≫ eqToHom (congrArg X heq₁) =
        seqStep X s m d₂ ≫ eqToHom (congrArg X heq₂) := by
    rintro d₁ _ rfl _ _; rfl
  rw [h1 (n + 1 - m) ((n - m) + 1) hsub (Nat.add_sub_of_le (Nat.le_succ_of_le h)) (by omega)]
  change (seqStep X s m (n - m) ≫ s (m + (n - m))) ≫ eqToHom _ =
    (seqStep X s m (n - m) ≫ eqToHom _) ≫ s n
  rw [Category.assoc, Category.assoc]
  congr 1
  have haux : ∀ (k : ℕ) (hk : k = n) (heq₁ : k + 1 = n + 1),
      s k ≫ eqToHom (congrArg X heq₁) = eqToHom (congrArg X hk) ≫ s n := by
    rintro _ rfl _; simp
  exact haux (m + (n - m)) (Nat.add_sub_of_le h) (by omega)

theorem seqMap_comp {ℰ : Type*} [Category ℰ] (X : ℕ → ℰ) (s : ∀ r, X r ⟶ X (r + 1))
    {a b c : ℕ} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    seqMap X s h₁ ≫ seqMap X s h₂ = seqMap X s (h₁.trans h₂) := by
  induction h₂ with
  | refl => rw [seqMap_refl, Category.comp_id]
  | @step k hk ih =>
    have h1 : b ≤ k := hk
    rw [seqMap_succ X s h1, ← Category.assoc, ih, seqMap_succ X s (h₁.trans h1)]

abbrev seqChain {ℰ : Type*} [Category ℰ] (X : ℕ → ℰ) (s : ∀ r, X r ⟶ X (r + 1)) :
    ℕ ⥤ ℰ where
  obj := X
  map h := seqMap X s (leOfHom h)
  map_id m := seqMap_refl X s m
  map_comp h₁ h₂ := (seqMap_comp X s (leOfHom h₁) (leOfHom h₂)).symm

abbrev seqNatTrans {ℰ : Type*} [Category ℰ] {X Y : ℕ → ℰ}
    {sX : ∀ r, X r ⟶ X (r + 1)} {sY : ∀ r, Y r ⟶ Y (r + 1)}
    (α : ∀ r, X r ⟶ Y r) (hα : ∀ r, sX r ≫ α (r + 1) = α r ≫ sY r) :
    seqChain X sX ⟶ seqChain Y sY where
  app := α
  naturality := fun m n h ↦ by
    have hle : m ≤ n := leOfHom h
    change seqMap X sX hle ≫ α n = α m ≫ seqMap Y sY hle
    clear h
    induction hle with
    | refl => rw [seqMap_refl, seqMap_refl, Category.id_comp, Category.comp_id]
    | @step k hk ih =>
      have hk' : m ≤ k := hk
      rw [seqMap_succ X sX hk', seqMap_succ Y sY hk', Category.assoc, hα k, ← Category.assoc, ih,
        Category.assoc]

/-- Stage `r` of iterating `arrowHornStep` on `f`, keeping the codomain definitionally `f.right`. -/
@[expose] def arrowHornStage (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) (r : ℕ) :
    Σ E : Cᵒᵖ ⥤ SSet.{u}, (E ⟶ f.right) :=
  match r with
  | 0 => ⟨f.left, f.hom⟩
  | r + 1 =>
    let st := arrowHornStage f r
    ⟨arrowHornStepObj (Arrow.mk st.2), arrowHornStepProj (Arrow.mk st.2)⟩

/-- Arrow at stage `r` of iterating `arrowHornStep` on `f`. -/
abbrev arrowHornStageArrow (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) (r : ℕ) : Arrow (Cᵒᵖ ⥤ SSet.{u}) :=
  Arrow.mk (arrowHornStage f r).2

/-- Transition morphism from stage `r` to stage `r + 1`. -/
abbrev arrowHornStageInl (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) (r : ℕ) :
    (arrowHornStage f r).1 ⟶ (arrowHornStage f (r + 1)).1 :=
  arrowHornStepInl (arrowHornStageArrow f r)

/-- Functorial stage map induced by `m : f ⟶ g`, together with its right-square witness. -/
@[expose] def arrowHornStageHomPair {f g : Arrow (Cᵒᵖ ⥤ SSet.{u})} (m : f ⟶ g) (r : ℕ) :
    { φ : arrowHornStageArrow f r ⟶ arrowHornStageArrow g r // φ.right = m.right } :=
  match r with
  | 0 => ⟨m, rfl⟩
  | r + 1 =>
    let prev := arrowHornStageHomPair m r
    ⟨Arrow.homMk
      (arrowHornStepMap prev.1)
      m.right
      (by
        have hr := arrowHornStepMap_proj prev.1
        rw [prev.2] at hr
        exact hr), rfl⟩

/-- Functorial stage map induced by `m : f ⟶ g`. -/
abbrev arrowHornStageHom {f g : Arrow (Cᵒᵖ ⥤ SSet.{u})} (m : f ⟶ g) (r : ℕ) :
    arrowHornStageArrow f r ⟶ arrowHornStageArrow g r :=
  (arrowHornStageHomPair m r).1

theorem arrowHornStageHom_right {f g : Arrow (Cᵒᵖ ⥤ SSet.{u})} (m : f ⟶ g) (r : ℕ) :
    (arrowHornStageHom m r).right = m.right :=
  (arrowHornStageHomPair m r).2

/-- The `ℕ`-chain `E_0 ⟶ E_1 ⟶ ...` of left objects of `arrowHornStage f r`. -/
abbrev arrowHornChain (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) : ℕ ⥤ (Cᵒᵖ ⥤ SSet.{u}) :=
  seqChain (fun r ↦ (arrowHornStage f r).1) (fun r ↦ arrowHornStageInl f r)

/-- Functoriality of `arrowHornChain` in `m : f ⟶ g`. -/
abbrev arrowHornChainMap {f g : Arrow (Cᵒᵖ ⥤ SSet.{u})} (m : f ⟶ g) :
    arrowHornChain f ⟶ arrowHornChain g :=
  seqNatTrans
    (fun r ↦ (arrowHornStageHom m r).left)
    (fun r ↦ arrowHornStepMap_inl (arrowHornStageHom m r))

/-- The `ω`-colimit object `arrowHornColim f := colimit (arrowHornChain f)`. -/
abbrev arrowHornColim (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) : Cᵒᵖ ⥤ SSet.{u} :=
  colimit (arrowHornChain f)

/-- The canonical map `f.left ⟶ arrowHornColim f`. -/
abbrev arrowHornInfIncl (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) : f.left ⟶ arrowHornColim f :=
  colimit.ι (arrowHornChain f) 0

/-- The cocone of projections `E_r ⟶ f.right`. -/
@[expose] def arrowHornProjCocone (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) :
    Cocone (arrowHornChain f) where
  pt := f.right
  ι :=
    { app := fun r ↦ (arrowHornStage f r).2
      naturality := fun m n h ↦ by
        have hle : m ≤ n := leOfHom h
        change seqMap (fun r ↦ (arrowHornStage f r).1) (fun r ↦ arrowHornStageInl f r) hle ≫
          (arrowHornStage f n).2 = (arrowHornStage f m).2 ≫ 𝟙 f.right
        rw [Category.comp_id]
        clear h
        induction hle with
        | refl => rw [seqMap_refl, Category.id_comp]
        | @step k hk ih =>
          rw [seqMap_succ _ _ hk, Category.assoc]
          change seqMap (fun r ↦ (arrowHornStage f r).1) (fun r ↦ arrowHornStageInl f r) hk ≫
            (arrowHornStepInl (arrowHornStageArrow f k) ≫
            arrowHornStepProj (arrowHornStageArrow f k)) = _
          rw [arrowHornStep_fac]
          exact ih }

/-- The induced projection `arrowHornColim f ⟶ f.right`. -/
abbrev arrowHornInfProj (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) : arrowHornColim f ⟶ f.right :=
  colimit.desc (arrowHornChain f) (arrowHornProjCocone f)

theorem arrowHornInf_fac (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) :
    arrowHornInfIncl f ≫ arrowHornInfProj f = f.hom :=
  colimit.ι_desc (arrowHornProjCocone f) 0

/-- Functorial map `arrowHornColim f ⟶ arrowHornColim g` induced by `m : f ⟶ g`. -/
abbrev arrowHornInfMap {f g : Arrow (Cᵒᵖ ⥤ SSet.{u})} (m : f ⟶ g) :
    arrowHornColim f ⟶ arrowHornColim g :=
  colimit.desc (arrowHornChain f)
    { pt := arrowHornColim g
      ι := arrowHornChainMap m ≫ (colimit.cocone (arrowHornChain g)).ι }

theorem arrowHornInfMap_incl {f g : Arrow (Cᵒᵖ ⥤ SSet.{u})} (m : f ⟶ g) :
    arrowHornInfIncl f ≫ arrowHornInfMap m = m.left ≫ arrowHornInfIncl g :=
  colimit.ι_desc _ 0

theorem arrowHornInfMap_proj {f g : Arrow (Cᵒᵖ ⥤ SSet.{u})} (m : f ⟶ g) :
    arrowHornInfMap m ≫ arrowHornInfProj g = arrowHornInfProj f ≫ m.right := by
  apply colimit.hom_ext; intro r
  rw [colimit.ι_desc_assoc]
  have h1 : colimit.ι (arrowHornChain f) r ≫ arrowHornInfProj f = (arrowHornStage f r).2 :=
    colimit.ι_desc (arrowHornProjCocone f) r
  rw [← Category.assoc, h1]
  change ((arrowHornStageHom m r).left ≫ colimit.ι (arrowHornChain g) r) ≫ arrowHornInfProj g =
    (arrowHornStage f r).2 ≫ m.right
  rw [Category.assoc]
  have h2 : colimit.ι (arrowHornChain g) r ≫ arrowHornInfProj g = (arrowHornStage g r).2 :=
    colimit.ι_desc (arrowHornProjCocone g) r
  rw [h2]
  have hw := (arrowHornStageHom m r).w
  rw [arrowHornStageHom_right] at hw
  exact hw

/-- At every `c : Cᵒᵖ`, `(arrowHornInfIncl f).app c` is anodyne (`SSet.anodyneExtensions`), hence
a weak equivalence in `SSet.{u}`. -/
theorem anodyne_arrowHornInfIncl (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) (c : Cᵒᵖ) :
    anodyneExtensions ((arrowHornInfIncl f).app c) := by
  rw [anodyneExtensions_eq_llp_rlp]
  intro E D p hp
  refine ⟨fun {u v} hsq ↦ ⟨?_⟩⟩
  let hcol : IsColimit (((evaluation _ _).obj c).mapCocone (colimit.cocone (arrowHornChain f))) :=
    isColimitOfPreserves ((evaluation _ _).obj c) (colimit.isColimit (arrowHornChain f))
  have hstep_map (r : ℕ) :
      (arrowHornChain f).map (homOfLE (Nat.le_succ r)) = arrowHornStageInl f r := by
    change seqMap (fun k ↦ (arrowHornStage f k).1) (fun k ↦ arrowHornStageInl f k)
      (Nat.le_succ_of_le (le_refl r)) = _
    rw [seqMap_succ _ _ (le_refl r), seqMap_refl, Category.id_comp]
  let lifts : ∀ r : ℕ, { l : ((arrowHornStage f r).1).obj c ⟶ E //
      l ≫ p = ((colimit.ι (arrowHornChain f) r).app c) ≫ v } := fun r ↦
    Nat.recOn r
      ⟨u, hsq.w⟩
      fun r ih ↦
        have hstep : HasLiftingProperty ((arrowHornStageInl f r).app c) p :=
          (anodyneExtensions_eq_llp_rlp ▸ anodyne_arrowHornStepInl (arrowHornStageArrow f r) c) p hp
        have hcsq : CommSq ih.1 ((arrowHornStageInl f r).app c) p
            ((colimit.ι (arrowHornChain f) (r + 1)).app c ≫ v) :=
          ⟨by
            rw [ih.2, ← Category.assoc]
            have hw := NatTrans.congr_app
              (colimit.w (arrowHornChain f) (homOfLE (Nat.le_succ r))) c
            rw [hstep_map r] at hw
            exact congrArg (· ≫ v) hw.symm⟩
        ⟨@CommSq.lift _ _ _ _ _ _ _ _ _ _ hcsq (hstep.sq_hasLift hcsq),
          @CommSq.fac_right _ _ _ _ _ _ _ _ _ _ hcsq (hstep.sq_hasLift hcsq)⟩
  have hlifts_step (r : ℕ) :
      ((arrowHornChain f).map (homOfLE (Nat.le_succ r))).app c ≫ (lifts (r + 1)).1 =
        (lifts r).1 := by
    rw [hstep_map r]
    have hstep : HasLiftingProperty ((arrowHornStageInl f r).app c) p :=
      (anodyneExtensions_eq_llp_rlp ▸ anodyne_arrowHornStepInl (arrowHornStageArrow f r) c) p hp
    have hcsq : CommSq (lifts r).1 ((arrowHornStageInl f r).app c) p
        ((colimit.ι (arrowHornChain f) (r + 1)).app c ≫ v) :=
      ⟨by
        rw [(lifts r).2, ← Category.assoc]
        have hw := NatTrans.congr_app
          (colimit.w (arrowHornChain f) (homOfLE (Nat.le_succ r))) c
        rw [hstep_map r] at hw
        exact congrArg (· ≫ v) hw.symm⟩
    exact @CommSq.fac_left _ _ _ _ _ _ _ _ _ _ hcsq (hstep.sq_hasLift hcsq)
  let coc : Cocone (arrowHornChain f ⋙ (evaluation _ _).obj c) :=
    { pt := E
      ι :=
        { app := fun r ↦ (lifts r).1
          naturality := fun m n h ↦ by
            have hle : m ≤ n := leOfHom h
            change (seqMap (fun k ↦ (arrowHornStage f k).1) (fun k ↦ arrowHornStageInl f k)
              hle).app c ≫ (lifts n).1 = (lifts m).1 ≫ 𝟙 E
            rw [Category.comp_id]
            clear h
            induction hle with
            | refl => rw [seqMap_refl]; simp
            | @step k hk ih =>
              rw [seqMap_succ _ _ hk, NatTrans.comp_app, Category.assoc]
              have hs := hlifts_step k
              rw [hstep_map k] at hs
              rw [hs, ih] } }
  let ell : (arrowHornColim f).obj c ⟶ E := hcol.desc coc
  refine ⟨⟨ell, ?_, hcol.hom_ext fun r ↦ ?_⟩⟩
  · exact hcol.fac coc 0
  · change ((colimit.ι (arrowHornChain f) r).app c ≫ ell) ≫ p = _
    have hfac : (colimit.ι (arrowHornChain f) r).app c ≫ ell = (lifts r).1 := hcol.fac coc r
    rw [hfac]
    exact (lifts r).2

/-- At every `c : Cᵒᵖ`, `(arrowHornInfProj f).app c` is a Kan fibration. -/
theorem fibration_arrowHornInfProj (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) (c : Cᵒᵖ) :
    Fibration ((arrowHornInfProj f).app c) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro K L i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  let idx : HornIdx.{u} := ULift.up ⟨n, k⟩
  refine ⟨fun {u v} hsq ↦ ⟨?_⟩⟩
  have hcol : IsColimit (((evaluation _ _).obj c).mapCocone (colimit.cocone (arrowHornChain f))) :=
    isColimitOfPreserves ((evaluation _ _).obj c) (colimit.isColimit (arrowHornChain f))
  have hcol_u : IsColimit ((((evaluation _ _).obj c).mapCocone
      (colimit.cocone (arrowHornChain f))).whisker (AsSmall.down : AsSmall.{u} ℕ ⥤ ℕ)) :=
    (IsColimit.whiskerEquivalenceEquiv (AsSmall.equiv (C := ℕ)).symm) hcol
  have : IsFinitelyPresentable.{u} (SSet.horn (n + 1) k : SSet.{u}) := inferInstance
  obtain ⟨r_u, u_r, hu_r⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hcol_u u
  let r : ℕ := (AsSmall.down : AsSmall.{u} ℕ ⥤ ℕ).obj r_u
  have hu_r' : u_r ≫ (colimit.ι (arrowHornChain f) r).app c = u := hu_r
  have hsq_r : hornIncl idx ≫ v = u_r ≫ ((arrowHornStage f r).2).app c := by
    have h1 : ((arrowHornStage f r).2).app c =
        (colimit.ι (arrowHornChain f) r).app c ≫ (arrowHornInfProj f).app c := by
      exact (NatTrans.congr_app (colimit.ι_desc (arrowHornProjCocone f) r) c).symm
    rw [h1, ← Category.assoc, hu_r']
    exact hsq.w.symm
  let sq_elt : (sqPresheaf (hornIncl idx) (arrowHornStage f r).2).obj c :=
    ⟨⟨u_r, v⟩, hsq_r⟩
  let toTgt : hornTgt idx ⟶ (arrowHornTgt (arrowHornStageArrow f r)).obj c :=
    ({ app := fun _ ↦ TypeCat.ofHom fun σ ↦ (sq_elt, σ)
       naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl } :
      hornTgt idx ⟶ (presheafTensor _ (hornTgt idx)).obj c) ≫
      (Limits.Sigma.ι (fun j : HornIdx.{u} ↦
        presheafTensor (sqPresheaf (hornIncl j) (arrowHornStage f r).2) (hornTgt j)) idx).app c
  let inl_r : (arrowHornTgt (arrowHornStageArrow f r)).obj c ⟶ ((arrowHornStage f (r + 1)).1).obj c :=
    (pushout.inl (arrowHornIncl (arrowHornStageArrow f r))
      (arrowHornEvLeft (arrowHornStageArrow f r))).app c
  let ell : hornTgt idx ⟶ (arrowHornColim f).obj c :=
    toTgt ≫ inl_r ≫ (colimit.ι (arrowHornChain f) (r + 1)).app c
  refine ⟨⟨ell, ?_, ?_⟩⟩
  · have hstep : hornIncl idx ≫ toTgt ≫ inl_r = u_r ≫ (arrowHornStageInl f r).app c := by
      let toSrc : hornSrc idx ⟶ (arrowHornSrc (arrowHornStageArrow f r)).obj c :=
        ({ app := fun _ ↦ TypeCat.ofHom fun σ ↦ (sq_elt, σ)
           naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl } :
          hornSrc idx ⟶ (presheafTensor _ (hornSrc idx)).obj c) ≫
          (Limits.Sigma.ι (fun j : HornIdx.{u} ↦
            presheafTensor (sqPresheaf (hornIncl j) (arrowHornStage f r).2) (hornSrc j)) idx).app c
      have h1 : hornIncl idx ≫ toTgt = toSrc ≫ (arrowHornIncl (arrowHornStageArrow f r)).app c := by
        dsimp only [toTgt, toSrc]
        have hι : (Limits.Sigma.ι (fun j : HornIdx.{u} ↦
              presheafTensor (sqPresheaf (hornIncl j) (arrowHornStage f r).2) (hornSrc j)) idx).app c ≫
            (arrowHornIncl (arrowHornStageArrow f r)).app c =
            (presheafTensorMapRight (sqPresheaf (hornIncl idx) (arrowHornStage f r).2)
              (hornIncl idx)).app c ≫
            (Limits.Sigma.ι (fun j : HornIdx.{u} ↦
              presheafTensor (sqPresheaf (hornIncl j) (arrowHornStage f r).2) (hornTgt j)) idx).app c :=
          NatTrans.congr_app
            (Limits.Sigma.ι_map (fun j : HornIdx.{u} ↦
              presheafTensorMapRight (sqPresheaf (hornIncl j) (arrowHornStage f r).2)
                (hornIncl j)) idx) c
        rw [Category.assoc, hι]
        rfl
      have h2 : toSrc ≫ (arrowHornEvLeft (arrowHornStageArrow f r)).app c = u_r := by
        dsimp only [toSrc]
        have hι : (Limits.Sigma.ι (fun j : HornIdx.{u} ↦
              presheafTensor (sqPresheaf (hornIncl j) (arrowHornStage f r).2) (hornSrc j)) idx).app c ≫
            (arrowHornEvLeft (arrowHornStageArrow f r)).app c =
            (sqTensorEvalLeft (hornIncl idx) (arrowHornStage f r).2).app c :=
          NatTrans.congr_app
            (colimit.ι_desc (Cofan.mk _ fun j : HornIdx.{u} ↦
              sqTensorEvalLeft (hornIncl j) (arrowHornStage f r).2) ⟨idx⟩) c
        rw [Category.assoc, hι]
        rfl
      have hpo : (arrowHornIncl (arrowHornStageArrow f r)).app c ≫ inl_r =
          (arrowHornEvLeft (arrowHornStageArrow f r)).app c ≫ (arrowHornStageInl f r).app c :=
        NatTrans.congr_app
          (pushout.condition (f := arrowHornIncl (arrowHornStageArrow f r))
            (g := arrowHornEvLeft (arrowHornStageArrow f r))) c
      rw [← Category.assoc, h1, Category.assoc, hpo, ← Category.assoc, h2]
    change hornIncl idx ≫ toTgt ≫ inl_r ≫ (colimit.ι (arrowHornChain f) (r + 1)).app c = u
    rw [← Category.assoc, ← Category.assoc]
    have hstep' : (hornIncl idx ≫ toTgt) ≫ inl_r = u_r ≫ (arrowHornStageInl f r).app c := by
      rw [Category.assoc]; exact hstep
    rw [hstep', Category.assoc]
    have hstep_map : (arrowHornChain f).map (homOfLE (Nat.le_succ r)) = arrowHornStageInl f r := by
      change seqMap (fun k ↦ (arrowHornStage f k).1) (fun k ↦ arrowHornStageInl f k)
        (Nat.le_succ_of_le (le_refl r)) = _
      rw [seqMap_succ _ _ (le_refl r), seqMap_refl, Category.id_comp]
    have hw : ((arrowHornChain f).map (homOfLE (Nat.le_succ r))).app c ≫
        (colimit.ι (arrowHornChain f) (r + 1)).app c = (colimit.ι (arrowHornChain f) r).app c :=
      NatTrans.congr_app
        (colimit.w (arrowHornChain f) (homOfLE (Nat.le_succ r))) c
    rw [hstep_map] at hw
    rw [hw, hu_r']
  · change (toTgt ≫ inl_r ≫ (colimit.ι (arrowHornChain f) (r + 1)).app c) ≫
      (arrowHornInfProj f).app c = v
    have hdesc : (colimit.ι (arrowHornChain f) (r + 1)).app c ≫ (arrowHornInfProj f).app c =
        ((arrowHornStage f (r + 1)).2).app c :=
      NatTrans.congr_app (colimit.ι_desc (arrowHornProjCocone f) (r + 1)) c
    have hpo : inl_r ≫ ((arrowHornStage f (r + 1)).2).app c =
        (arrowHornEvRight (arrowHornStageArrow f r)).app c :=
      NatTrans.congr_app
        (pushout.inl_desc (arrowHornEvRight (arrowHornStageArrow f r))
          (arrowHornStage f r).2 (arrowHornEv_comm (arrowHornStageArrow f r))) c
    have hι : (Limits.Sigma.ι (fun j : HornIdx.{u} ↦
          presheafTensor (sqPresheaf (hornIncl j) (arrowHornStage f r).2) (hornTgt j)) idx).app c ≫
        (arrowHornEvRight (arrowHornStageArrow f r)).app c =
        (sqTensorEvalRight (hornIncl idx) (arrowHornStage f r).2).app c :=
      NatTrans.congr_app
        (colimit.ι_desc (Cofan.mk _ fun j : HornIdx.{u} ↦
          sqTensorEvalRight (hornIncl j) (arrowHornStage f r).2) ⟨idx⟩) c
    simp only [toTgt, Category.assoc]
    rw [hdesc, hpo, hι]
    rfl

/-- Helper: `Φ.map (homPresheafMapRight K f)` is an isomorphism whenever `K` is finite and
`(simplicialLift Φ).map f` is an isomorphism. -/
private theorem isIso_homPresheafMapRight_of_isIso {D : Type u} [SmallCategory D]
    {J' : GrothendieckTopology D} (Φ : (Cᵒᵖ ⥤ Type u) ⥤ Sheaf J' (Type u))
    [PreservesFiniteLimits Φ] (K : SSet.{u}) [K.Finite] {X Y : Cᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y)
    (hf : IsIso ((simplicialLift Φ).map f)) :
    IsIso (Φ.map (homPresheafMapRight K f)) := by
  have hcomm := homPresheafComparison_naturality_right Φ K f
  have hEval : IsIso (evalSheafMapRight K ((simplicialLift Φ).map f)) := by
    refine ⟨evalSheafMapRight K (inv ((simplicialLift Φ).map f)), ?_, ?_⟩
    · apply Sheaf.hom_ext; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
      intro (φ : K ⟶ _)
      change (φ ≫ ((sShvToPShGen J').map ((simplicialLift Φ).map f)).app d) ≫
          ((sShvToPShGen J').map (inv ((simplicialLift Φ).map f))).app d = φ
      rw [Category.assoc, ← NatTrans.comp_app, ← (sShvToPShGen J').map_comp, IsIso.hom_inv_id,
        (sShvToPShGen J').map_id]
      exact Category.comp_id φ
    · apply Sheaf.hom_ext; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
      intro (φ : K ⟶ _)
      change (φ ≫ ((sShvToPShGen J').map (inv ((simplicialLift Φ).map f))).app d) ≫
          ((sShvToPShGen J').map ((simplicialLift Φ).map f)).app d = φ
      rw [Category.assoc, ← NatTrans.comp_app, ← (sShvToPShGen J').map_comp, IsIso.inv_hom_id,
        (sShvToPShGen J').map_id]
      exact Category.comp_id φ
  have : IsIso (Φ.map (homPresheafMapRight K f) ≫ homPresheafComparison Φ K Y) := by
    rw [hcomm]; infer_instance
  exact IsIso.of_isIso_comp_right _ (homPresheafComparison Φ K Y)

/-- If `Φ` preserves colimits and finite limits, then `arrowHornStepMap` and `arrowHornInfMap`
preserve `simplicialLift Φ`-isomorphisms. -/
theorem isIso_simplicialLift_arrowHornStepMap {D : Type u} [SmallCategory D]
    {J' : GrothendieckTopology D} (Φ : (Cᵒᵖ ⥤ Type u) ⥤ Sheaf J' (Type u))
    [PreservesColimits Φ] [PreservesFiniteLimits Φ]
    {f g : Arrow (Cᵒᵖ ⥤ SSet.{u})} (m : f ⟶ g)
    (hmL : IsIso ((simplicialLift Φ).map m.left))
    (hmR : IsIso ((simplicialLift Φ).map m.right)) :
    IsIso ((simplicialLift Φ).map (arrowHornStepMap m)) := by
  have : PreservesColimits (simplicialLift Φ) := by
    dsimp only [simplicialLift]
    have : PreservesColimits ((Functor.whiskeringRight SimplexCategoryᵒᵖ (Cᵒᵖ ⥤ Type u)
        (Sheaf J' (Type u))).obj Φ) :=
      { preservesColimitsOfShape := fun {J} _ ↦ ⟨fun {F} ↦ ⟨fun {c} hc ↦ ⟨by
          apply evaluationJointlyReflectsColimits
          intro n
          exact isColimitOfPreserves Φ (isColimitOfPreserves ((evaluation _ _).obj n) hc)⟩⟩⟩ }
    exact comp_preservesColimits _ _
  -- Show `Φ.map (sqPresheafMap (hornIncl idx) m)` is an iso for every `idx`
  have hsqIso (idx : HornIdx.{u}) : IsIso (Φ.map (sqPresheafMap (hornIncl idx) m)) := by
    have hpbF := (isPullback_sqPresheaf (hornIncl idx) f.hom).map Φ
    have hpbG := (isPullback_sqPresheaf (hornIncl idx) g.hom).map Φ
    have hisoK : IsIso (Φ.map (homPresheafMapRight (hornSrc idx) m.left)) :=
      isIso_homPresheafMapRight_of_isIso Φ (hornSrc idx) m.left hmL
    have hisoL : IsIso (Φ.map (homPresheafMapRight (hornTgt idx) m.right)) :=
      isIso_homPresheafMapRight_of_isIso Φ (hornTgt idx) m.right hmR
    have hisoKR : IsIso (Φ.map (homPresheafMapRight (hornSrc idx) m.right)) :=
      isIso_homPresheafMapRight_of_isIso Φ (hornSrc idx) m.right hmR
    let τ : cospan (Φ.map (homPresheafMapRight (hornSrc idx) f.hom))
        (Φ.map (homPresheafMapLeft (hornIncl idx) f.right)) ⟶
        cospan (Φ.map (homPresheafMapRight (hornSrc idx) g.hom))
        (Φ.map (homPresheafMapLeft (hornIncl idx) g.right)) :=
      { app := fun j ↦ match j with
          | .left => Φ.map (homPresheafMapRight (hornSrc idx) m.left)
          | .right => Φ.map (homPresheafMapRight (hornTgt idx) m.right)
          | .one => Φ.map (homPresheafMapRight (hornSrc idx) m.right)
        naturality := fun j₁ j₂ u ↦ by
          rcases u with (_ | _ | _)
          · simp
          · simp only [cospan_map_inl, ← Φ.map_comp]
            congr 1; apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext
            intro (φ : hornSrc idx ⟶ f.left.obj c)
            change (φ ≫ f.hom.app c) ≫ m.right.app c = (φ ≫ m.left.app c) ≫ g.hom.app c
            rw [Category.assoc, Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app, m.w]
          · simp only [cospan_map_inr, ← Φ.map_comp]
            congr 1 }
    refine isIso_of_natTrans_isLimit τ hpbF.isLimit hpbG.isLimit
      (Φ.map (sqPresheafMap (hornIncl idx) m)) (fun j ↦ ?_)
      (fun j ↦ by rcases j with (_ | (_ | _)); exact hisoKR; exact hisoK; exact hisoL)
    rcases j with (_ | (_ | _))
    · change Φ.map _ ≫ Φ.map _ ≫ Φ.map _ = (Φ.map _ ≫ Φ.map _) ≫ Φ.map _
      rw [← Φ.map_comp, ← Φ.map_comp, ← Φ.map_comp, ← Φ.map_comp]; congr 1
      apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext; intro ⟨⟨u, _⟩, _⟩
      change (u ≫ m.left.app c) ≫ g.hom.app c = (u ≫ f.hom.app c) ≫ m.right.app c
      rw [Category.assoc, Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app, m.w]
    · change Φ.map _ ≫ Φ.map _ = Φ.map _ ≫ Φ.map _
      rw [← Φ.map_comp, ← Φ.map_comp]; rfl
    · change Φ.map _ ≫ Φ.map _ = Φ.map _ ≫ Φ.map _
      rw [← Φ.map_comp, ← Φ.map_comp]; rfl
  -- Coproducts of isos are isos under `simplicialLift Φ`
  have hcopIso (K : HornIdx.{u} → SSet.{u}) :
      IsIso ((simplicialLift Φ).map (Limits.Sigma.map fun idx : HornIdx.{u} ↦
        presheafTensorMapLeft (sqPresheafMap (hornIncl idx) m) (K idx))) := by
    let hcF := isColimitOfPreserves (simplicialLift Φ) (coproductIsCoproduct
      fun idx : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl idx) f.hom) (K idx))
    let hcG := isColimitOfPreserves (simplicialLift Φ) (coproductIsCoproduct
      fun idx : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl idx) g.hom) (K idx))
    have hidx (idx : HornIdx.{u}) : IsIso ((simplicialLift Φ).map
        (presheafTensorMapLeft (sqPresheafMap (hornIncl idx) m) (K idx))) :=
      isIso_simplicialLift_presheafTensorMapLeft Φ _ (hsqIso idx) (K idx)
    let coc : Cocone (Discrete.functor (fun idx : HornIdx.{u} ↦
        presheafTensor (sqPresheaf (hornIncl idx) g.hom) (K idx)) ⋙ simplicialLift Φ) :=
      discreteCompCocone (simplicialLift Φ) _ fun idx : HornIdx.{u} ↦
        inv ((simplicialLift Φ).map (presheafTensorMapLeft (sqPresheafMap (hornIncl idx) m) (K idx))) ≫
          (simplicialLift Φ).map (Limits.Sigma.ι
            (fun j : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl j) f.hom) (K j)) idx)
    let ψ := hcG.desc coc
    refine ⟨ψ, hcF.hom_ext fun idx ↦ ?_, hcG.hom_ext fun idx ↦ ?_⟩
    · rcases idx with ⟨idx⟩
      change (simplicialLift Φ).map (Limits.Sigma.ι _ idx) ≫ (simplicialLift Φ).map _ ≫ ψ =
        (simplicialLift Φ).map (Limits.Sigma.ι _ idx) ≫ 𝟙 _
      rw [← Category.assoc, ← (simplicialLift Φ).map_comp, Limits.Sigma.ι_map,
        (simplicialLift Φ).map_comp, Category.assoc]
      have hfac := hcG.fac coc ⟨idx⟩
      change (simplicialLift Φ).map (Limits.Sigma.ι _ idx) ≫ ψ = _ at hfac
      rw [hfac, IsIso.hom_inv_id_assoc, Category.comp_id]
    · rcases idx with ⟨idx⟩
      change (simplicialLift Φ).map (Limits.Sigma.ι
          (fun j : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl j) g.hom) (K j)) idx) ≫
        ψ ≫ (simplicialLift Φ).map _ =
        (simplicialLift Φ).map (Limits.Sigma.ι
          (fun j : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl j) g.hom) (K j)) idx) ≫ 𝟙 _
      rw [← Category.assoc]
      have hfac := hcG.fac coc ⟨idx⟩
      change (simplicialLift Φ).map (Limits.Sigma.ι
          (fun j : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl j) g.hom) (K j)) idx) ≫ ψ = _ at hfac
      rw [hfac, Category.assoc, ← (simplicialLift Φ).map_comp, Limits.Sigma.ι_map,
        (simplicialLift Φ).map_comp, IsIso.inv_hom_id_assoc, Category.comp_id]
  have hS := hcopIso hornSrc
  have hT := hcopIso hornTgt
  have hpoF := (IsPushout.of_hasPushout (arrowHornIncl f) (arrowHornEvLeft f)).map (simplicialLift Φ)
  have hpoG := (IsPushout.of_hasPushout (arrowHornIncl g) (arrowHornEvLeft g)).map (simplicialLift Φ)
  let mS := Limits.Sigma.map fun idx : HornIdx.{u} ↦
    presheafTensorMapLeft (sqPresheafMap (hornIncl idx) m) (hornSrc idx)
  let mT := Limits.Sigma.map fun idx : HornIdx.{u} ↦
    presheafTensorMapLeft (sqPresheafMap (hornIncl idx) m) (hornTgt idx)
  let ψ : (simplicialLift Φ).obj (arrowHornStepObj g) ⟶ (simplicialLift Φ).obj (arrowHornStepObj f) :=
    hpoG.desc
      (inv ((simplicialLift Φ).map mT) ≫ (simplicialLift Φ).map (pushout.inl _ _))
      (inv ((simplicialLift Φ).map m.left) ≫ (simplicialLift Φ).map (arrowHornStepInl f))
      (by
        have h1 : mS ≫ arrowHornIncl g = arrowHornIncl f ≫ mT := by
          apply Limits.Sigma.hom_ext; intro idx
          change Limits.Sigma.ι _ idx ≫ Limits.Sigma.map _ ≫ Limits.Sigma.map _ =
            Limits.Sigma.ι _ idx ≫ Limits.Sigma.map _ ≫ Limits.Sigma.map _
          rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map,
            ← Category.assoc, ← Category.assoc]
          congr 1
        have h2 : mS ≫ arrowHornEvLeft g = arrowHornEvLeft f ≫ m.left := by
          apply Limits.Sigma.hom_ext; intro idx
          change Limits.Sigma.ι _ idx ≫ Limits.Sigma.map _ ≫ Limits.Sigma.desc _ =
            Limits.Sigma.ι _ idx ≫ Limits.Sigma.desc _ ≫ m.left
          rw [Limits.Sigma.ι_map_assoc, colimit.ι_desc, Cofan.mk_ι_app, colimit.ι_desc_assoc,
            Cofan.mk_ι_app]
          apply NatTrans.ext; funext c; apply NatTrans.ext; funext deg
          apply ConcreteCategory.hom_ext; intro ⟨s, σ⟩; rfl
        have h1' : (simplicialLift Φ).map (arrowHornIncl g) ≫ inv ((simplicialLift Φ).map mT) =
            inv ((simplicialLift Φ).map mS) ≫ (simplicialLift Φ).map (arrowHornIncl f) := by
          rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← (simplicialLift Φ).map_comp,
            ← (simplicialLift Φ).map_comp, h1]
        have h2' : (simplicialLift Φ).map (arrowHornEvLeft g) ≫ inv ((simplicialLift Φ).map m.left) =
            inv ((simplicialLift Φ).map mS) ≫ (simplicialLift Φ).map (arrowHornEvLeft f) := by
          rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← (simplicialLift Φ).map_comp,
            ← (simplicialLift Φ).map_comp, h2]
        rw [← Category.assoc, h1', Category.assoc, hpoF.w, ← Category.assoc, ← h2', Category.assoc])
  refine ⟨ψ, hpoF.hom_ext ?_ ?_, hpoG.hom_ext ?_ ?_⟩
  · rw [← Category.assoc, ← (simplicialLift Φ).map_comp, pushout.inl_desc,
      (simplicialLift Φ).map_comp, Category.assoc, hpoG.inl_desc, IsIso.hom_inv_id_assoc,
      Category.comp_id]
  · rw [← Category.assoc, ← (simplicialLift Φ).map_comp, pushout.inr_desc,
      (simplicialLift Φ).map_comp, Category.assoc, hpoG.inr_desc, IsIso.hom_inv_id_assoc,
      Category.comp_id]
  · rw [hpoG.inl_desc_assoc, Category.assoc, ← (simplicialLift Φ).map_comp, pushout.inl_desc,
      (simplicialLift Φ).map_comp, IsIso.inv_hom_id_assoc, Category.comp_id]
  · rw [hpoG.inr_desc_assoc, Category.assoc, ← (simplicialLift Φ).map_comp, pushout.inr_desc,
      (simplicialLift Φ).map_comp, IsIso.inv_hom_id_assoc, Category.comp_id]

theorem isIso_simplicialLift_arrowHornInfMap {D : Type u} [SmallCategory D]
    {J' : GrothendieckTopology D} (Φ : (Cᵒᵖ ⥤ Type u) ⥤ Sheaf J' (Type u))
    [PreservesColimits Φ] [PreservesFiniteLimits Φ]
    {f g : Arrow (Cᵒᵖ ⥤ SSet.{u})} (m : f ⟶ g)
    (hmL : IsIso ((simplicialLift Φ).map m.left))
    (hmR : IsIso ((simplicialLift Φ).map m.right)) :
    IsIso ((simplicialLift Φ).map (arrowHornInfMap m)) := by
  have : PreservesColimitsOfSize.{0, 0} Φ := preservesColimitsOfSize_shrink.{0, u, 0, u} Φ
  have : PreservesColimitsOfSize.{0, 0} (simplicialLift Φ) := by
    dsimp only [simplicialLift]
    have : PreservesColimitsOfSize.{0, 0} ((Functor.whiskeringRight SimplexCategoryᵒᵖ (Cᵒᵖ ⥤ Type u)
        (Sheaf J' (Type u))).obj Φ) :=
      { preservesColimitsOfShape := fun {J} _ ↦ ⟨fun {F} ↦ ⟨fun {c} hc ↦ ⟨by
          apply evaluationJointlyReflectsColimits
          intro n
          exact isColimitOfPreserves Φ (isColimitOfPreserves ((evaluation _ _).obj n) hc)⟩⟩⟩ }
    exact inferInstance
  have hstage (r : ℕ) : IsIso ((simplicialLift Φ).map (arrowHornStageHom m r).left) := by
    induction r with
    | zero => exact hmL
    | succ r ih =>
      have hR : IsIso ((simplicialLift Φ).map (arrowHornStageHom m r).right) := by
        rw [arrowHornStageHom_right]; exact hmR
      exact isIso_simplicialLift_arrowHornStepMap Φ (arrowHornStageHom m r) ih hR
  let hcF := isColimitOfPreserves (simplicialLift Φ) (colimit.isColimit (arrowHornChain f))
  let hcG := isColimitOfPreserves (simplicialLift Φ) (colimit.isColimit (arrowHornChain g))
  let invStage (r : ℕ) : (simplicialLift Φ).obj ((arrowHornStage g r).1) ⟶
      (simplicialLift Φ).obj ((arrowHornStage f r).1) :=
    @CategoryTheory.inv _ _ _ _ ((simplicialLift Φ).map (arrowHornStageHom m r).left) (hstage r)
  let coc : Cocone (arrowHornChain g ⋙ simplicialLift Φ) :=
    { pt := (simplicialLift Φ).obj (arrowHornColim f)
      ι :=
        { app := fun r ↦ invStage r ≫ (simplicialLift Φ).map (colimit.ι (arrowHornChain f) r)
          naturality := fun r₁ r₂ h ↦ by
            have := hstage r₁; have := hstage r₂
            change (simplicialLift Φ).map ((arrowHornChain g).map h) ≫
                invStage r₂ ≫ (simplicialLift Φ).map (colimit.ι (arrowHornChain f) r₂) =
              (invStage r₁ ≫ (simplicialLift Φ).map (colimit.ι (arrowHornChain f) r₁)) ≫
                𝟙 ((simplicialLift Φ).obj (arrowHornColim f))
            rw [Category.comp_id, ← Category.assoc]
            have hnat : (simplicialLift Φ).map ((arrowHornChain g).map h) ≫ invStage r₂ =
                invStage r₁ ≫ (simplicialLift Φ).map ((arrowHornChain f).map h) := by
              dsimp only [invStage]
              rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp,
                ← (simplicialLift Φ).map_comp, ← (simplicialLift Φ).map_comp]
              exact congrArg (simplicialLift Φ).map ((arrowHornChainMap m).naturality h).symm
            rw [hnat, Category.assoc, ← (simplicialLift Φ).map_comp, colimit.w] } }
  let ψ := hcG.desc coc
  refine ⟨ψ, hcF.hom_ext fun r ↦ ?_, hcG.hom_ext fun r ↦ ?_⟩
  · have := hstage r
    change (simplicialLift Φ).map (colimit.ι (arrowHornChain f) r) ≫
      (simplicialLift Φ).map (arrowHornInfMap m) ≫ ψ =
      (simplicialLift Φ).map (colimit.ι (arrowHornChain f) r) ≫ 𝟙 _
    rw [← Category.assoc, ← (simplicialLift Φ).map_comp]
    have h1 : colimit.ι (arrowHornChain f) r ≫ arrowHornInfMap m =
        (arrowHornStageHom m r).left ≫ colimit.ι (arrowHornChain g) r := colimit.ι_desc _ r
    rw [h1, (simplicialLift Φ).map_comp, Category.assoc]
    have hfac : (simplicialLift Φ).map (colimit.ι (arrowHornChain g) r) ≫ ψ =
        invStage r ≫ (simplicialLift Φ).map (colimit.ι (arrowHornChain f) r) := hcG.fac coc r
    rw [hfac]
    dsimp only [invStage]
    rw [IsIso.hom_inv_id_assoc, Category.comp_id]
  · have := hstage r
    change (simplicialLift Φ).map (colimit.ι (arrowHornChain g) r) ≫ ψ ≫
      (simplicialLift Φ).map (arrowHornInfMap m) =
      (simplicialLift Φ).map (colimit.ι (arrowHornChain g) r) ≫ 𝟙 _
    rw [← Category.assoc]
    have hfac : (simplicialLift Φ).map (colimit.ι (arrowHornChain g) r) ≫ ψ =
        invStage r ≫ (simplicialLift Φ).map (colimit.ι (arrowHornChain f) r) := hcG.fac coc r
    rw [hfac, Category.assoc, ← (simplicialLift Φ).map_comp]
    have h1 : colimit.ι (arrowHornChain f) r ≫ arrowHornInfMap m =
        (arrowHornStageHom m r).left ≫ colimit.ι (arrowHornChain g) r := colimit.ι_desc _ r
    rw [h1, (simplicialLift Φ).map_comp]
    dsimp only [invStage]
    rw [IsIso.inv_hom_id_assoc, Category.comp_id]

end ArrowHornInf

/-! ### Section 3: Local bijections are local equivalences & `boolLocSimplicial` preserves/reflects -/

section MainEquivalences

/-- **Local bijections are local equivalences:** For any small site `(C, J)`, any morphism
`η : P ⟶ Q` of simplicial presheaves whose degreewise sheafification is an isomorphism is in
`localEquivalences J`. -/
theorem isLocalEquivalence_of_isLocallyBijective {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {P Q : Cᵒᵖ ⥤ SSet.{u}} (η : P ⟶ Q)
    (hη : ∀ m : SimplexCategoryᵒᵖ,
      IsIso ((presheafToSheaf J (Type u)).map (((presheafSSetEquiv C).functor.map η).app m))) :
    IsLocalEquivalence J η := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  let Φ := presheafToSheaf J (Type u)
  have hIsoη : IsIso ((simplicialLift Φ).map η) := by
    have : ∀ m, IsIso (((simplicialLift Φ).map η).app m) := hη
    exact NatIso.isIso_of_isIso_app _
  -- Helper: `arrowHornColim (Arrow.mk (terminal.from X))` is pointwise Kan
  have hTopKan : (⊤_ SSet.{u}).KanComplex := by
    have h1 : terminal.from (⊤_ SSet.{u}) = 𝟙 (⊤_ SSet.{u}) := terminal.hom_ext _ _
    refine ⟨?_⟩
    rw [h1]
    exact MorphismProperty.id_mem _ _
  have hKanOfTerm : ∀ (X : Cᵒᵖ ⥤ SSet.{u}) (c : Cᵒᵖ),
      ((arrowHornColim (Arrow.mk (terminal.from X))).obj c).KanComplex := by
    intro X c
    let : Fibration ((arrowHornInfProj (Arrow.mk (terminal.from X))).app c) :=
      fibration_arrowHornInfProj _ c
    let hlim := isLimitOfPreserves ((evaluation Cᵒᵖ SSet.{u}).obj c) terminalIsTerminal
    have hterm : IsTerminal ((⊤_ (Cᵒᵖ ⥤ SSet.{u})).obj c) :=
      IsTerminal.ofUniqueHom
        (fun Y ↦ hlim.lift { pt := Y, π := { app := fun j ↦ j.as.elim, naturality := fun j ↦ j.as.elim } })
        (fun Y m ↦ hlim.uniq { pt := Y, π := { app := fun j ↦ j.as.elim, naturality := fun j ↦ j.as.elim } }
          m (fun j ↦ j.as.elim))
    let eT : ((⊤_ (Cᵒᵖ ⥤ SSet.{u})).obj c) ≅ ⊤_ SSet.{u} :=
      hterm.uniqueUpToIso terminalIsTerminal
    have hcomp : (arrowHornInfProj (Arrow.mk (terminal.from X))).app c ≫ eT.hom =
        terminal.from _ := Subsingleton.elim _ _
    let : Fibration eT.hom := inferInstance
    have : Fibration (terminal.from ((arrowHornColim (Arrow.mk (terminal.from X))).obj c)) := by
      rw [← hcomp]; exact inferInstance
    exact isFibrant_of_fibration (terminal.from _)
  -- Step 1: Fibrant replacement via `arrowHornInf` on `terminal.from`
  let fP : Arrow (Cᵒᵖ ⥤ SSet.{u}) := Arrow.mk (terminal.from P)
  let fQ : Arrow (Cᵒᵖ ⥤ SSet.{u}) := Arrow.mk (terminal.from Q)
  let mT : fP ⟶ fQ := Arrow.homMk η (𝟙 _) (terminal.hom_ext _ _)
  let P_inf := arrowHornColim fP
  let Q_inf := arrowHornColim fQ
  let iP : P ⟶ P_inf := arrowHornInfIncl fP
  let iQ : Q ⟶ Q_inf := arrowHornInfIncl fQ
  let η_inf : P_inf ⟶ Q_inf := arrowHornInfMap mT
  have hP_kan (c : Cᵒᵖ) : (P_inf.obj c).KanComplex := hKanOfTerm P c
  have hQ_kan (c : Cᵒᵖ) : (Q_inf.obj c).KanComplex := hKanOfTerm Q c
  have hIso_η_inf : IsIso ((simplicialLift Φ).map η_inf) :=
    isIso_simplicialLift_arrowHornInfMap Φ mT hIsoη (by
      change IsIso ((simplicialLift Φ).map (𝟙 _))
      rw [(simplicialLift Φ).map_id]
      exact inferInstanceAs (IsIso (𝟙 _)))
  -- Step 2: Factor `𝟙 P_inf` and `η_inf` via `arrowHornInf`
  let mA : Arrow.mk (𝟙 P_inf) ⟶ Arrow.mk η_inf := Arrow.homMk (𝟙 P_inf) η_inf (by simp)
  let E₀ := arrowHornColim (Arrow.mk (𝟙 P_inf))
  let E := arrowHornColim (Arrow.mk η_inf)
  let p₀ : E₀ ⟶ P_inf := arrowHornInfProj (Arrow.mk (𝟙 P_inf))
  let p : E ⟶ Q_inf := arrowHornInfProj (Arrow.mk η_inf)
  let a : E₀ ⟶ E := arrowHornInfMap mA
  have hp₀_fib (c : Cᵒᵖ) : Fibration (p₀.app c) := fibration_arrowHornInfProj _ c
  have hp_fib (c : Cᵒᵖ) : Fibration (p.app c) := fibration_arrowHornInfProj _ c
  have hE_kan (c : Cᵒᵖ) : (E.obj c).KanComplex := by
    let : (Q_inf.obj c).KanComplex := hQ_kan c
    let : Fibration (p.app c) := hp_fib c
    exact isFibrant_of_fibration (p.app c)
  have hIso_a : IsIso ((simplicialLift Φ).map a) :=
    isIso_simplicialLift_arrowHornInfMap Φ mA (by
      change IsIso ((simplicialLift Φ).map (𝟙 _))
      rw [(simplicialLift Φ).map_id]
      exact inferInstanceAs (IsIso (𝟙 _))) hIso_η_inf
  -- `p₀` is a pointwise trivial Kan fibration (fibration + weak equivalence)
  have hp₀_triv (c : Cᵒᵖ) : SSet.modelCategoryQuillen.I.rlp (p₀.app c) := by
    have hincl_weq : WeakEquivalence ((arrowHornInfIncl (Arrow.mk (𝟙 P_inf))).app c) :=
      (weakEquivalence_iff _).2
        ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
          (anodyne_arrowHornInfIncl (Arrow.mk (𝟙 P_inf)) c)).2
    have hfac : (arrowHornInfIncl (Arrow.mk (𝟙 P_inf))).app c ≫ p₀.app c = 𝟙 (P_inf.obj c) :=
      NatTrans.congr_app (arrowHornInf_fac (Arrow.mk (𝟙 P_inf))) c
    have hid_weq : WeakEquivalence (𝟙 (P_inf.obj c)) :=
      (weakEquivalence_iff _).2 (MorphismProperty.id_mem _ _)
    have hp₀_weq : WeakEquivalence (p₀.app c) :=
      weakEquivalence_of_precomp_of_fac hfac
    let : Fibration (p₀.app c) := hp₀_fib c
    intro K L i hi
    have : Mono i := SSet.modelCategoryQuillen.I_le_monomorphisms i hi
    have : Cofibration i := (SSet.modelCategoryQuillen.cofibration_iff i).2 inferInstance
    infer_instance
  -- Step 3: Show `HasLocalSimplicialLifts J p` using `sqPresheaf` + `Φ`
  have hloc_p : HasLocalSimplicialLifts J p := by
    intro c n u v hsq
    have hsurj : Presheaf.IsLocallySurjective J (liftToSq (SSet.boundary n).ι p) := by
      rw [← Presheaf.isLocallySurjective_presheafToSheaf_map_iff J,
        Sheaf.isLocallySurjective_iff_epi' (A := Type u)]
      have hproj : a ≫ p = p₀ ≫ η_inf := arrowHornInfMap_proj mA
      let sqMap : sqPresheaf (SSet.boundary n).ι p₀ ⟶ sqPresheaf (SSet.boundary n).ι p :=
        sqPresheafMap (SSet.boundary n).ι
          (Arrow.homMk (f := Arrow.mk p₀) (g := Arrow.mk p) a η_inf hproj)
      have hcomm : liftToSq (SSet.boundary n).ι p₀ ≫ sqMap =
          homPresheafMapRight (Δ[n] : SSet.{u}) a ≫ liftToSq (SSet.boundary n).ι p := by
        apply NatTrans.ext; funext x; apply ConcreteCategory.hom_ext; intro (l : Δ[n] ⟶ E₀.obj x)
        apply Subtype.ext; ext1
        · change (SSet.boundary n).ι ≫ l ≫ a.app x = (SSet.boundary n).ι ≫ l ≫ a.app x; rfl
        · change (l ≫ p₀.app x) ≫ η_inf.app x = (l ≫ a.app x) ≫ p.app x
          rw [Category.assoc, Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app, hproj]
      have hsurj₀ : Presheaf.IsLocallySurjective J (liftToSq (SSet.boundary n).ι p₀) := by
        rw [isLocallySurjective_liftToSq_iff]
        intro d u₀ v₀ hsq₀
        refine J.superset_covering ?_ (J.top_mem d)
        intro e g _
        have : HasLiftingProperty (SSet.boundary n).ι (p₀.app (op e)) :=
          hp₀_triv (op e) _ (SSet.modelCategoryQuillen.boundary_ι_mem_I n)
        have hcsq : CommSq (u₀ ≫ E₀.map g.op) (SSet.boundary n).ι (p₀.app (op e))
            (v₀ ≫ P_inf.map g.op) :=
          ⟨by rw [Category.assoc, p₀.naturality g.op, ← Category.assoc, ← hsq₀, Category.assoc]⟩
        exact ⟨hcsq.lift, hcsq.fac_left, hcsq.fac_right⟩
      have hEpi₀ : Epi (Φ.map (liftToSq (SSet.boundary n).ι p₀)) := by
        have : Sheaf.IsLocallySurjective (Φ.map (liftToSq (SSet.boundary n).ι p₀)) :=
          (Presheaf.isLocallySurjective_presheafToSheaf_map_iff J _).2 hsurj₀
        exact Sheaf.epi_of_isLocallySurjective _
      have hIso_sqMap : IsIso (Φ.map sqMap) := by
        have hpb₀ := (isPullback_sqPresheaf (SSet.boundary n).ι p₀).map Φ
        have hpb₁ := (isPullback_sqPresheaf (SSet.boundary n).ι p).map Φ
        have h₁ := isIso_homPresheafMapRight_of_isIso Φ (∂Δ[n] : SSet.{u}) a hIso_a
        have h₂ := isIso_homPresheafMapRight_of_isIso Φ (Δ[n] : SSet.{u}) η_inf hIso_η_inf
        have h₃ := isIso_homPresheafMapRight_of_isIso Φ (∂Δ[n] : SSet.{u}) η_inf hIso_η_inf
        let τ : cospan (Φ.map (homPresheafMapRight (∂Δ[n] : SSet.{u}) p₀))
            (Φ.map (homPresheafMapLeft (SSet.boundary n).ι P_inf)) ⟶
            cospan (Φ.map (homPresheafMapRight (∂Δ[n] : SSet.{u}) p))
            (Φ.map (homPresheafMapLeft (SSet.boundary n).ι Q_inf)) :=
          { app := fun j ↦ match j with
              | .left => Φ.map (homPresheafMapRight (∂Δ[n] : SSet.{u}) a)
              | .right => Φ.map (homPresheafMapRight (Δ[n] : SSet.{u}) η_inf)
              | .one => Φ.map (homPresheafMapRight (∂Δ[n] : SSet.{u}) η_inf)
            naturality := fun j₁ j₂ u ↦ by
              rcases u with (_ | _ | _)
              · simp
              · simp only [cospan_map_inl, ← Φ.map_comp]
                congr 1; apply NatTrans.ext; funext x; apply ConcreteCategory.hom_ext
                intro (φ : (∂Δ[n] : SSet.{u}) ⟶ E₀.obj x)
                change (φ ≫ p₀.app x) ≫ η_inf.app x = (φ ≫ a.app x) ≫ p.app x
                rw [Category.assoc, Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app, hproj]
              · simp only [cospan_map_inr, ← Φ.map_comp]
                congr 1 }
        refine isIso_of_natTrans_isLimit τ hpb₀.isLimit hpb₁.isLimit (Φ.map sqMap)
          (fun j ↦ ?_) (fun j ↦ by rcases j with (_ | (_ | _)); exact h₃; exact h₁; exact h₂)
        rcases j with (_ | (_ | _))
        · change Φ.map _ ≫ Φ.map _ ≫ Φ.map _ = (Φ.map _ ≫ Φ.map _) ≫ Φ.map _
          rw [← Φ.map_comp, ← Φ.map_comp, ← Φ.map_comp, ← Φ.map_comp]; congr 1
          apply NatTrans.ext; funext x; apply ConcreteCategory.hom_ext; intro ⟨⟨u₀, _⟩, _⟩
          change (u₀ ≫ a.app x) ≫ p.app x = (u₀ ≫ p₀.app x) ≫ η_inf.app x
          rw [Category.assoc, Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app, hproj]
        · change Φ.map _ ≫ Φ.map _ = Φ.map _ ≫ Φ.map _
          rw [← Φ.map_comp, ← Φ.map_comp]; rfl
        · change Φ.map _ ≫ Φ.map _ = Φ.map _ ≫ Φ.map _
          rw [← Φ.map_comp, ← Φ.map_comp]; rfl
      have hEpi_comp : Epi (Φ.map (homPresheafMapRight (Δ[n] : SSet.{u}) a) ≫
          Φ.map (liftToSq (SSet.boundary n).ι p)) := by
        rw [← Φ.map_comp, ← hcomm, Φ.map_comp]
        infer_instance
      exact epi_of_epi_fac (show Φ.map (homPresheafMapRight (Δ[n] : SSet.{u}) a) ≫
        Φ.map (liftToSq (SSet.boundary n).ι p) = _ from rfl)
    exact (isLocallySurjective_liftToSq_iff J (SSet.boundary n).ι p).1 hsurj c u v hsq
  -- Step 4: Conclude `IsLocalEquivalence J η` by 2-out-of-3
  have hp_weq : (localEquivalences J) p :=
    (isLocalEquivalence_iff_hasLocalSimplicialLifts J p hE_kan hQ_kan hp_fib).2 hloc_p
  have hiP_weq : (localEquivalences J) iP :=
    diagramWeakEquivalences_le_localEquivalences J iP
      fun c ↦ ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
        (anodyne_arrowHornInfIncl fP c)).2
  have hiQ_weq : (localEquivalences J) iQ :=
    diagramWeakEquivalences_le_localEquivalences J iQ
      fun c ↦ ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
        (anodyne_arrowHornInfIncl fQ c)).2
  have hj_weq : (localEquivalences J) (arrowHornInfIncl (Arrow.mk η_inf)) :=
    diagramWeakEquivalences_le_localEquivalences J _
      fun c ↦ ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
        (anodyne_arrowHornInfIncl (Arrow.mk η_inf) c)).2
  have hη_inf_weq : (localEquivalences J) η_inf := by
    have hfac : arrowHornInfIncl (Arrow.mk η_inf) ≫ p = η_inf := arrowHornInf_fac (Arrow.mk η_inf)
    rw [← hfac]
    exact (localEquivalences J).comp_mem _ _ hj_weq hp_weq
  have hη_iQ : (localEquivalences J) (η ≫ iQ) := by
    have hcomm : η ≫ iQ = iP ≫ η_inf := (arrowHornInfMap_incl mT).symm
    rw [hcomm]
    exact (localEquivalences J).comp_mem _ _ hiP_weq hη_inf_weq
  exact (localEquivalences J).of_postcomp η iQ hiQ_weq hη_iQ

/-- Degreewise sheafification `sToSheafify B P` on a complete Boolean algebra `B` is a local
equivalence. -/
theorem isLocalEquivalence_sToSheafify {B : Type u} [CompleteBooleanAlgebra B]
    (P : Bᵒᵖ ⥤ SSet.{u}) :
    IsLocalEquivalence (frameTopology B) (sToSheafify B P) := by
  apply isLocalEquivalence_of_isLocallyBijective (frameTopology B) (sToSheafify B P)
  intro m
  have htri := (sheafificationAdjunction (frameTopology B) (Type u)).left_triangle_components
    (((presheafSSetEquiv B).functor.obj P).obj m)
  let c_app := (sheafificationAdjunction (frameTopology B) (Type u)).counit.app
    ((presheafToSheaf (frameTopology B) (Type u)).obj (((presheafSSetEquiv B).functor.obj P).obj m))
  have h1 : (presheafToSheaf (frameTopology B) (Type u)).map
      (((presheafSSetEquiv B).functor.map (sToSheafify B P)).app m) ≫ c_app = 𝟙 _ := htri
  have hcomp : IsIso ((presheafToSheaf (frameTopology B) (Type u)).map
      (((presheafSSetEquiv B).functor.map (sToSheafify B P)).app m) ≫ c_app) := by
    rw [h1]; exact inferInstanceAs (IsIso (𝟙 _))
  have hc : IsIso c_app :=
    inferInstanceAs (IsIso ((sheafificationAdjunction (frameTopology B) (Type u)).counit.app _))
  exact @IsIso.of_isIso_comp_right _ _ _ _ _
    ((presheafToSheaf (frameTopology B) (Type u)).map
      (((presheafSSetEquiv B).functor.map (sToSheafify B P)).app m)) c_app hc hcomp

/-- If `u : (sShvToPSh B).obj Z ⟶ P'` is a local equivalence in `Bᵒᵖ ⥤ SSet.{u}`, then
`(sShvToPSh B).map ((sSheafify B).map u)` is also a local equivalence. -/
theorem isLocalEquivalence_sSheafify_map {B : Type u} [CompleteBooleanAlgebra B]
    {Z : sShv B} {P' : Bᵒᵖ ⥤ SSet.{u}} (u : (sShvToPSh B).obj Z ⟶ P')
    (hu : IsLocalEquivalence (frameTopology B) u) :
    IsLocalEquivalence (frameTopology B) ((sShvToPSh B).map ((sSheafify B).map u)) := by
  have hnat : u ≫ sToSheafify B P' =
      sToSheafify B ((sShvToPSh B).obj Z) ≫ (sShvToPSh B).map ((sSheafify B).map u) :=
    (sSheafifyAdjunction B).unit.naturality u
  have hcomp : (localEquivalences (frameTopology B))
      (sToSheafify B ((sShvToPSh B).obj Z) ≫ (sShvToPSh B).map ((sSheafify B).map u)) := by
    rw [← hnat]
    exact (localEquivalences (frameTopology B)).comp_mem _ _ hu (isLocalEquivalence_sToSheafify P')
  have hiso : (localEquivalences (frameTopology B)) (sToSheafify B ((sShvToPSh B).obj Z)) :=
    isomorphisms_le_localEquivalences (frameTopology B) _ (show IsIso _ from inferInstance)
  exact (localEquivalences (frameTopology B)).of_precomp _ _ hiso hcomp

/-- **Boolean localization preserves and reflects local equivalences:** For any small poset site
`(P, K)` and any morphism `f : F ⟶ G` in `Pᵒᵖ ⥤ SSet.{u}`, `f` is a `K`-local equivalence iff
`(sShvToPSh _).map ((boolLocSimplicial K).map f)` is a `boolTopology K`-local equivalence. -/
theorem isLocalEquivalence_iff_boolLocSimplicial {P : Type u} [PartialOrder P]
    (K : GrothendieckTopology P) {F G : Pᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G) :
    IsLocalEquivalence K f ↔
      IsLocalEquivalence (boolTopology K)
        ((sShvToPSh (BoolTarget K)).map ((boolLocSimplicial K).map f)) := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  let B := BoolTarget K
  let JB := boolTopology K
  let Φ := boolLoc K
  let Φs := boolLocSimplicial K
  -- Helper: `Φs` sends `arrowHornInfIncl g` to a `JB`-local equivalence for ANY arrow `g`!
  have hbool_incl : ∀ (g : Arrow (Pᵒᵖ ⥤ SSet.{u})),
      (localEquivalences JB) ((sShvToPSh B).map (Φs.map (arrowHornInfIncl g))) := by
    intro g
    have hstep : ∀ (h : Arrow (Pᵒᵖ ⥤ SSet.{u})),
        (localEquivalences JB) ((sShvToPSh B).map (Φs.map (arrowHornStepInl h))) := by
      intro h
      let htenIso (A : Pᵒᵖ ⥤ Type u) (K₀ : SSet.{u}) :
          Φs.obj (presheafTensor A K₀) ≅ (sSheafify B).obj (presheafTensor (Φ.obj A).obj K₀) :=
        let eA : Φ.obj A ≅ (presheafToSheaf JB (Type u)).obj (Φ.obj A).obj :=
          (asIso ((sheafificationAdjunction JB (Type u)).counit.app (Φ.obj A))).symm
        let ιP (m : SimplexCategoryᵒᵖ) (σ : K₀.obj m) :
            A ⟶ ((presheafSSetEquiv P).functor.obj (presheafTensor A K₀)).obj m :=
          { app := fun _ ↦ TypeCat.ofHom fun x ↦ (x, σ)
            naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
        let ιB (m : SimplexCategoryᵒᵖ) (σ : K₀.obj m) :
            (Φ.obj A).obj ⟶
              ((presheafSSetEquiv B).functor.obj (presheafTensor (Φ.obj A).obj K₀)).obj m :=
          { app := fun _ ↦ TypeCat.ofHom fun x ↦ (x, σ)
            naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
        let hc₁ (m : SimplexCategoryᵒᵖ) :=
          isColimitOfPreserves Φ (isColimit_presheafTensor_deg A K₀ m)
        let hc₂ (m : SimplexCategoryᵒᵖ) :=
          isColimitOfPreserves (presheafToSheaf JB (Type u))
            (isColimit_presheafTensor_deg (Φ.obj A).obj K₀ m)
        let coc₁ (m : SimplexCategoryᵒᵖ) := discreteCompCocone Φ
          ((presheafToSheaf JB (Type u)).obj
            (((presheafSSetEquiv B).functor.obj (presheafTensor (Φ.obj A).obj K₀)).obj m))
          fun σ : K₀.obj m ↦ eA.hom ≫ (presheafToSheaf JB (Type u)).map (ιB m σ)
        let coc₂ (m : SimplexCategoryᵒᵖ) := discreteCompCocone (presheafToSheaf JB (Type u))
          (Φ.obj (((presheafSSetEquiv P).functor.obj (presheafTensor A K₀)).obj m))
          fun σ : K₀.obj m ↦ eA.inv ≫ Φ.map (ιP m σ)
        NatIso.ofComponents (fun m ↦
          { hom := (hc₁ m).desc (coc₁ m)
            inv := (hc₂ m).desc (coc₂ m)
            hom_inv_id := (hc₁ m).hom_ext fun ⟨σ⟩ ↦ by
              change Φ.map (ιP m σ) ≫ (hc₁ m).desc (coc₁ m) ≫ (hc₂ m).desc (coc₂ m) =
                Φ.map (ιP m σ) ≫ 𝟙 _
              rw [← Category.assoc]
              have hfac₁ : Φ.map (ιP m σ) ≫ (hc₁ m).desc (coc₁ m) =
                  eA.hom ≫ (presheafToSheaf JB (Type u)).map (ιB m σ) := (hc₁ m).fac (coc₁ m) ⟨σ⟩
              have hfac₂ : (presheafToSheaf JB (Type u)).map (ιB m σ) ≫ (hc₂ m).desc (coc₂ m) =
                  eA.inv ≫ Φ.map (ιP m σ) := (hc₂ m).fac (coc₂ m) ⟨σ⟩
              rw [hfac₁, Category.assoc, hfac₂, Iso.hom_inv_id_assoc, Category.comp_id]
            inv_hom_id := (hc₂ m).hom_ext fun ⟨σ⟩ ↦ by
              change (presheafToSheaf JB (Type u)).map (ιB m σ) ≫
                (hc₂ m).desc (coc₂ m) ≫ (hc₁ m).desc (coc₁ m) =
                (presheafToSheaf JB (Type u)).map (ιB m σ) ≫ 𝟙 _
              rw [← Category.assoc]
              have hfac₂ : (presheafToSheaf JB (Type u)).map (ιB m σ) ≫ (hc₂ m).desc (coc₂ m) =
                  eA.inv ≫ Φ.map (ιP m σ) := (hc₂ m).fac (coc₂ m) ⟨σ⟩
              have hfac₁ : Φ.map (ιP m σ) ≫ (hc₁ m).desc (coc₁ m) =
                  eA.hom ≫ (presheafToSheaf JB (Type u)).map (ιB m σ) := (hc₁ m).fac (coc₁ m) ⟨σ⟩
              rw [hfac₂, Category.assoc, hfac₁, Iso.inv_hom_id_assoc, Category.comp_id] })
          (fun {m₁ m₂} θ ↦ (hc₁ m₁).hom_ext fun ⟨σ⟩ ↦ by
            change Φ.map (ιP m₁ σ) ≫
              Φ.map (((presheafSSetEquiv P).functor.obj (presheafTensor A K₀)).map θ) ≫
                (hc₁ m₂).desc (coc₁ m₂) =
              Φ.map (ιP m₁ σ) ≫ (hc₁ m₁).desc (coc₁ m₁) ≫
                (presheafToSheaf JB (Type u)).map
                  (((presheafSSetEquiv B).functor.obj (presheafTensor (Φ.obj A).obj K₀)).map θ)
            have h1 : ιP m₁ σ ≫ ((presheafSSetEquiv P).functor.obj (presheafTensor A K₀)).map θ =
                ιP m₂ (K₀.map θ σ) := rfl
            have h2 : ιB m₁ σ ≫ ((presheafSSetEquiv B).functor.obj
                (presheafTensor (Φ.obj A).obj K₀)).map θ = ιB m₂ (K₀.map θ σ) := rfl
            have hfac₁ : Φ.map (ιP m₁ σ) ≫ (hc₁ m₁).desc (coc₁ m₁) =
                eA.hom ≫ (presheafToSheaf JB (Type u)).map (ιB m₁ σ) := (hc₁ m₁).fac (coc₁ m₁) ⟨σ⟩
            have hfac₂ : Φ.map (ιP m₂ (K₀.map θ σ)) ≫ (hc₁ m₂).desc (coc₁ m₂) =
                eA.hom ≫ (presheafToSheaf JB (Type u)).map (ιB m₂ (K₀.map θ σ)) :=
              (hc₁ m₂).fac (coc₁ m₂) ⟨K₀.map θ σ⟩
            rw [← Category.assoc, ← Φ.map_comp, h1, hfac₂, ← Category.assoc, hfac₁, Category.assoc,
              ← (presheafToSheaf JB (Type u)).map_comp, h2])
      have htenIso_fac (A : Pᵒᵖ ⥤ Type u) (K₀ : SSet.{u}) (m : SimplexCategoryᵒᵖ) (σ : K₀.obj m) :
          Φ.map ({ app := fun _ ↦ TypeCat.ofHom fun x ↦ (x, σ)
                   naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl } :
              A ⟶ ((presheafSSetEquiv P).functor.obj (presheafTensor A K₀)).obj m) ≫
            (htenIso A K₀).hom.app m =
          (asIso ((sheafificationAdjunction JB (Type u)).counit.app (Φ.obj A))).symm.hom ≫
            (presheafToSheaf JB (Type u)).map
              ({ app := fun _ ↦ TypeCat.ofHom fun x ↦ (x, σ)
                 naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl } :
                (Φ.obj A).obj ⟶
                  ((presheafSSetEquiv B).functor.obj (presheafTensor (Φ.obj A).obj K₀)).obj m) :=
        (isColimitOfPreserves Φ (isColimit_presheafTensor_deg A K₀ m)).fac _ ⟨σ⟩
      let S_B : Bᵒᵖ ⥤ SSet.{u} := ∐ fun idx : HornIdx.{u} ↦
        presheafTensor (Φ.obj (sqPresheaf (hornIncl idx) h.hom)).obj (hornSrc idx)
      let T_B : Bᵒᵖ ⥤ SSet.{u} := ∐ fun idx : HornIdx.{u} ↦
        presheafTensor (Φ.obj (sqPresheaf (hornIncl idx) h.hom)).obj (hornTgt idx)
      let incl_B : S_B ⟶ T_B := Limits.Sigma.map fun idx ↦
        presheafTensorMapRight _ (hornIncl idx)
      let hS_iso : Φs.obj (arrowHornSrc h) ≅ (sSheafify B).obj S_B := by
        let hc₁ := isColimitOfPreserves Φs (coproductIsCoproduct
          fun idx : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl idx) h.hom) (hornSrc idx))
        let hc₂ := isColimitOfPreserves (sSheafify B) (coproductIsCoproduct
          fun idx : HornIdx.{u} ↦
            presheafTensor (Φ.obj (sqPresheaf (hornIncl idx) h.hom)).obj (hornSrc idx))
        let coc₁ := discreteCompCocone Φs ((sSheafify B).obj S_B) fun idx : HornIdx.{u} ↦
          (htenIso (sqPresheaf (hornIncl idx) h.hom) (hornSrc idx)).hom ≫
            (sSheafify B).map (Limits.Sigma.ι
              (fun j : HornIdx.{u} ↦
                presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornSrc j)) idx)
        let coc₂ := discreteCompCocone (sSheafify B) (Φs.obj (arrowHornSrc h)) fun idx : HornIdx.{u} ↦
          (htenIso (sqPresheaf (hornIncl idx) h.hom) (hornSrc idx)).inv ≫
            Φs.map (Limits.Sigma.ι
              (fun j : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl j) h.hom) (hornSrc j)) idx)
        exact
          { hom := hc₁.desc coc₁
            inv := hc₂.desc coc₂
            hom_inv_id := hc₁.hom_ext fun ⟨idx⟩ ↦ by
              change Φs.map (Limits.Sigma.ι
                (fun j : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl j) h.hom) (hornSrc j)) idx) ≫
                hc₁.desc coc₁ ≫ hc₂.desc coc₂ =
                Φs.map (Limits.Sigma.ι
                (fun j : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl j) h.hom) (hornSrc j)) idx) ≫ 𝟙 _
              rw [← Category.assoc]
              have hfac₁ : Φs.map (Limits.Sigma.ι
                    (fun j : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl j) h.hom) (hornSrc j)) idx) ≫
                  hc₁.desc coc₁ =
                  (htenIso (sqPresheaf (hornIncl idx) h.hom) (hornSrc idx)).hom ≫
                    (sSheafify B).map (Limits.Sigma.ι
                      (fun j : HornIdx.{u} ↦
                        presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornSrc j)) idx) :=
                hc₁.fac coc₁ ⟨idx⟩
              have hfac₂ : (sSheafify B).map (Limits.Sigma.ι
                    (fun j : HornIdx.{u} ↦
                      presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornSrc j)) idx) ≫
                  hc₂.desc coc₂ =
                  (htenIso (sqPresheaf (hornIncl idx) h.hom) (hornSrc idx)).inv ≫
                    Φs.map (Limits.Sigma.ι
                      (fun j : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl j) h.hom) (hornSrc j)) idx) :=
                hc₂.fac coc₂ ⟨idx⟩
              rw [hfac₁, Category.assoc, hfac₂, Iso.hom_inv_id_assoc, Category.comp_id]
            inv_hom_id := hc₂.hom_ext fun ⟨idx⟩ ↦ by
              change (sSheafify B).map (Limits.Sigma.ι
                (fun j : HornIdx.{u} ↦
                  presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornSrc j)) idx) ≫
                hc₂.desc coc₂ ≫ hc₁.desc coc₁ =
                (sSheafify B).map (Limits.Sigma.ι
                (fun j : HornIdx.{u} ↦
                  presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornSrc j)) idx) ≫ 𝟙 _
              rw [← Category.assoc]
              have hfac₂ : (sSheafify B).map (Limits.Sigma.ι
                    (fun j : HornIdx.{u} ↦
                      presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornSrc j)) idx) ≫
                  hc₂.desc coc₂ =
                  (htenIso (sqPresheaf (hornIncl idx) h.hom) (hornSrc idx)).inv ≫
                    Φs.map (Limits.Sigma.ι
                      (fun j : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl j) h.hom) (hornSrc j)) idx) :=
                hc₂.fac coc₂ ⟨idx⟩
              have hfac₁ : Φs.map (Limits.Sigma.ι
                    (fun j : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl j) h.hom) (hornSrc j)) idx) ≫
                  hc₁.desc coc₁ =
                  (htenIso (sqPresheaf (hornIncl idx) h.hom) (hornSrc idx)).hom ≫
                    (sSheafify B).map (Limits.Sigma.ι
                      (fun j : HornIdx.{u} ↦
                        presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornSrc j)) idx) :=
                hc₁.fac coc₁ ⟨idx⟩
              rw [hfac₂, Category.assoc, hfac₁, Iso.inv_hom_id_assoc, Category.comp_id] }
      let hT_iso : Φs.obj (arrowHornTgt h) ≅ (sSheafify B).obj T_B := by
        let hc₁ := isColimitOfPreserves Φs (coproductIsCoproduct
          fun idx : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl idx) h.hom) (hornTgt idx))
        let hc₂ := isColimitOfPreserves (sSheafify B) (coproductIsCoproduct
          fun idx : HornIdx.{u} ↦
            presheafTensor (Φ.obj (sqPresheaf (hornIncl idx) h.hom)).obj (hornTgt idx))
        let coc₁ := discreteCompCocone Φs ((sSheafify B).obj T_B) fun idx : HornIdx.{u} ↦
          (htenIso (sqPresheaf (hornIncl idx) h.hom) (hornTgt idx)).hom ≫
            (sSheafify B).map (Limits.Sigma.ι
              (fun j : HornIdx.{u} ↦
                presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornTgt j)) idx)
        let coc₂ := discreteCompCocone (sSheafify B) (Φs.obj (arrowHornTgt h)) fun idx : HornIdx.{u} ↦
          (htenIso (sqPresheaf (hornIncl idx) h.hom) (hornTgt idx)).inv ≫
            Φs.map (Limits.Sigma.ι
              (fun j : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl j) h.hom) (hornTgt j)) idx)
        exact
          { hom := hc₁.desc coc₁
            inv := hc₂.desc coc₂
            hom_inv_id := hc₁.hom_ext fun ⟨idx⟩ ↦ by
              change Φs.map (Limits.Sigma.ι
                (fun j : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl j) h.hom) (hornTgt j)) idx) ≫
                hc₁.desc coc₁ ≫ hc₂.desc coc₂ =
                Φs.map (Limits.Sigma.ι
                (fun j : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl j) h.hom) (hornTgt j)) idx) ≫ 𝟙 _
              rw [← Category.assoc]
              have hfac₁ : Φs.map (Limits.Sigma.ι
                    (fun j : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl j) h.hom) (hornTgt j)) idx) ≫
                  hc₁.desc coc₁ =
                  (htenIso (sqPresheaf (hornIncl idx) h.hom) (hornTgt idx)).hom ≫
                    (sSheafify B).map (Limits.Sigma.ι
                      (fun j : HornIdx.{u} ↦
                        presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornTgt j)) idx) :=
                hc₁.fac coc₁ ⟨idx⟩
              have hfac₂ : (sSheafify B).map (Limits.Sigma.ι
                    (fun j : HornIdx.{u} ↦
                      presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornTgt j)) idx) ≫
                  hc₂.desc coc₂ =
                  (htenIso (sqPresheaf (hornIncl idx) h.hom) (hornTgt idx)).inv ≫
                    Φs.map (Limits.Sigma.ι
                      (fun j : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl j) h.hom) (hornTgt j)) idx) :=
                hc₂.fac coc₂ ⟨idx⟩
              rw [hfac₁, Category.assoc, hfac₂, Iso.hom_inv_id_assoc, Category.comp_id]
            inv_hom_id := hc₂.hom_ext fun ⟨idx⟩ ↦ by
              change (sSheafify B).map (Limits.Sigma.ι
                (fun j : HornIdx.{u} ↦
                  presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornTgt j)) idx) ≫
                hc₂.desc coc₂ ≫ hc₁.desc coc₁ =
                (sSheafify B).map (Limits.Sigma.ι
                (fun j : HornIdx.{u} ↦
                  presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornTgt j)) idx) ≫ 𝟙 _
              rw [← Category.assoc]
              have hfac₂ : (sSheafify B).map (Limits.Sigma.ι
                    (fun j : HornIdx.{u} ↦
                      presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornTgt j)) idx) ≫
                  hc₂.desc coc₂ =
                  (htenIso (sqPresheaf (hornIncl idx) h.hom) (hornTgt idx)).inv ≫
                    Φs.map (Limits.Sigma.ι
                      (fun j : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl j) h.hom) (hornTgt j)) idx) :=
                hc₂.fac coc₂ ⟨idx⟩
              have hfac₁ : Φs.map (Limits.Sigma.ι
                    (fun j : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl j) h.hom) (hornTgt j)) idx) ≫
                  hc₁.desc coc₁ =
                  (htenIso (sqPresheaf (hornIncl idx) h.hom) (hornTgt idx)).hom ≫
                    (sSheafify B).map (Limits.Sigma.ι
                      (fun j : HornIdx.{u} ↦
                        presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornTgt j)) idx) :=
                hc₁.fac coc₁ ⟨idx⟩
              rw [hfac₂, Category.assoc, hfac₁, Iso.inv_hom_id_assoc, Category.comp_id] }
      have hnat_ST : Φs.map (arrowHornIncl h) ≫ hT_iso.hom = hS_iso.hom ≫ (sSheafify B).map incl_B := by
        let hc₁ := isColimitOfPreserves Φs (coproductIsCoproduct
          fun idx : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl idx) h.hom) (hornSrc idx))
        apply hc₁.hom_ext; rintro ⟨idx⟩
        change Φs.map (Limits.Sigma.ι _ idx) ≫ Φs.map (arrowHornIncl h) ≫ hT_iso.hom =
          Φs.map (Limits.Sigma.ι _ idx) ≫ hS_iso.hom ≫ (sSheafify B).map incl_B
        rw [← Category.assoc, ← Φs.map_comp, arrowHornIncl, Limits.Sigma.ι_map, Φs.map_comp,
          Category.assoc]
        have hfacT : Φs.map (Limits.Sigma.ι _ idx) ≫ hT_iso.hom =
            (htenIso (sqPresheaf (hornIncl idx) h.hom) (hornTgt idx)).hom ≫
              (sSheafify B).map (Limits.Sigma.ι
                (fun k : HornIdx.{u} ↦
                  presheafTensor (Φ.obj (sqPresheaf (hornIncl k) h.hom)).obj (hornTgt k)) idx) :=
          (isColimitOfPreserves Φs (coproductIsCoproduct
            fun j : HornIdx.{u} ↦ presheafTensor (sqPresheaf (hornIncl j) h.hom) (hornTgt j))).fac _ ⟨idx⟩
        have hfacS : Φs.map (Limits.Sigma.ι _ idx) ≫ hS_iso.hom =
            (htenIso (sqPresheaf (hornIncl idx) h.hom) (hornSrc idx)).hom ≫
              (sSheafify B).map (Limits.Sigma.ι
                (fun k : HornIdx.{u} ↦
                  presheafTensor (Φ.obj (sqPresheaf (hornIncl k) h.hom)).obj (hornSrc k)) idx) :=
          hc₁.fac _ ⟨idx⟩
        rw [hfacT, ← Category.assoc]
        rw [← Category.assoc (Φs.map (Limits.Sigma.ι _ idx)), hfacS]
        rw [Category.assoc, Category.assoc, ← (sSheafify B).map_comp, Limits.Sigma.ι_map,
          (sSheafify B).map_comp, ← Category.assoc, ← Category.assoc]
        congr 1
        apply NatTrans.ext; funext m
        let hcD := isColimitOfPreserves Φ
          (isColimit_presheafTensor_deg (sqPresheaf (hornIncl idx) h.hom) (hornSrc idx) m)
        apply hcD.hom_ext; rintro ⟨σ⟩
        let ιS : sqPresheaf (hornIncl idx) h.hom ⟶
            ((presheafSSetEquiv P).functor.obj (presheafTensor _ (hornSrc idx))).obj m :=
          { app := fun _ ↦ TypeCat.ofHom fun x ↦ (x, σ)
            naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
        let ιT : sqPresheaf (hornIncl idx) h.hom ⟶
            ((presheafSSetEquiv P).functor.obj (presheafTensor _ (hornTgt idx))).obj m :=
          { app := fun _ ↦ TypeCat.ofHom fun x ↦ (x, (hornIncl idx).app m σ)
            naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
        let ιBS : (Φ.obj (sqPresheaf (hornIncl idx) h.hom)).obj ⟶
            ((presheafSSetEquiv B).functor.obj (presheafTensor _ (hornSrc idx))).obj m :=
          { app := fun _ ↦ TypeCat.ofHom fun x ↦ (x, σ)
            naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
        let ιBT : (Φ.obj (sqPresheaf (hornIncl idx) h.hom)).obj ⟶
            ((presheafSSetEquiv B).functor.obj (presheafTensor _ (hornTgt idx))).obj m :=
          { app := fun _ ↦ TypeCat.ofHom fun x ↦ (x, (hornIncl idx).app m σ)
            naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
        let fSrc : Φ.obj (((presheafSSetEquiv P).functor.obj
              (presheafTensor (sqPresheaf (hornIncl idx) h.hom) (hornSrc idx))).obj m) ⟶
            (presheafToSheaf JB (Type u)).obj (((presheafSSetEquiv B).functor.obj
              (presheafTensor (Φ.obj (sqPresheaf (hornIncl idx) h.hom)).obj (hornSrc idx))).obj m) :=
          (htenIso _ (hornSrc idx)).hom.app m
        let fTgt : Φ.obj (((presheafSSetEquiv P).functor.obj
              (presheafTensor (sqPresheaf (hornIncl idx) h.hom) (hornTgt idx))).obj m) ⟶
            (presheafToSheaf JB (Type u)).obj (((presheafSSetEquiv B).functor.obj
              (presheafTensor (Φ.obj (sqPresheaf (hornIncl idx) h.hom)).obj (hornTgt idx))).obj m) :=
          (htenIso _ (hornTgt idx)).hom.app m
        change Φ.map ιS ≫
            Φ.map (((presheafSSetEquiv P).functor.map (presheafTensorMapRight _ (hornIncl idx))).app m) ≫
              fTgt =
          Φ.map ιS ≫ fSrc ≫
            (presheafToSheaf JB (Type u)).map
              (((presheafSSetEquiv B).functor.map (presheafTensorMapRight _ (hornIncl idx))).app m)
        rw [← Category.assoc, ← Φ.map_comp]
        have h1 : ιS ≫ ((presheafSSetEquiv P).functor.map (presheafTensorMapRight _ (hornIncl idx))).app m = ιT := rfl
        have h2 : ιBS ≫ ((presheafSSetEquiv B).functor.map (presheafTensorMapRight _ (hornIncl idx))).app m = ιBT := rfl
        rw [h1, ← Category.assoc]
        have hfacSrc : Φ.map ιS ≫ fSrc =
            (asIso ((sheafificationAdjunction JB (Type u)).counit.app (Φ.obj _))).symm.hom ≫
              (presheafToSheaf JB (Type u)).map ιBS :=
          htenIso_fac (sqPresheaf (hornIncl idx) h.hom) (hornSrc idx) m σ
        have hfacTgt : Φ.map ιT ≫ fTgt =
            (asIso ((sheafificationAdjunction JB (Type u)).counit.app (Φ.obj _))).symm.hom ≫
              (presheafToSheaf JB (Type u)).map ιBT :=
          htenIso_fac (sqPresheaf (hornIncl idx) h.hom) (hornTgt idx) m ((hornIncl idx).app m σ)
        rw [hfacSrc, hfacTgt, Category.assoc, ← (presheafToSheaf JB (Type u)).map_comp, h2]
      -- Map `S_B ⟶ (sShvToPSh B).obj (Φs.obj h.left)` by adjunction
      let ev_B : S_B ⟶ (sShvToPSh B).obj (Φs.obj h.left) :=
        ((sSheafifyAdjunction B).homEquiv S_B (Φs.obj h.left))
          (hS_iso.inv ≫ Φs.map (arrowHornEvLeft h))
      let P_po : Bᵒᵖ ⥤ SSet.{u} := pushout incl_B ev_B
      let u_B : (sShvToPSh B).obj (Φs.obj h.left) ⟶ P_po := pushout.inr incl_B ev_B
      -- `u_B` is pointwise anodyne (hence in `localEquivalences JB`)!
      have hu_B_weq : IsLocalEquivalence JB u_B := by
        apply diagramWeakEquivalences_le_localEquivalences JB u_B
        intro b
        refine ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1 ?_).2
        rw [anodyneExtensions_eq_llp_rlp]
        intro E' D' p' hp'
        have hpo_b : IsPushout (incl_B.app b) (ev_B.app b) ((pushout.inl incl_B ev_B).app b)
            (u_B.app b) :=
          (IsPushout.of_hasPushout incl_B ev_B).map ((evaluation _ _).obj b)
        have hincl_b : HasLiftingProperty (incl_B.app b) p' := by
          refine ⟨fun {u₀ v₀} hsq₀ ↦ ⟨?_⟩⟩
          have hcopS : IsColimit (((evaluation _ _).obj b).mapCocone
              (Cofan.mk S_B (Limits.Sigma.ι _))) :=
            isColimitOfPreserves ((evaluation _ _).obj b) (coproductIsCoproduct _)
          have hcopT : IsColimit (((evaluation _ _).obj b).mapCocone
              (Cofan.mk T_B (Limits.Sigma.ι _))) :=
            isColimitOfPreserves ((evaluation _ _).obj b) (coproductIsCoproduct _)
          have hlift_idx (idx : HornIdx.{u}) :
              HasLiftingProperty ((presheafTensorMapRight
                (Φ.obj (sqPresheaf (hornIncl idx) h.hom)).obj (hornIncl idx)).app b) p' := by
            refine ⟨fun {u₁ v₁} hsq₁ ↦ ⟨?_⟩⟩
            let hcS := isColimit_presheafTensor_obj (Φ.obj (sqPresheaf (hornIncl idx) h.hom)).obj (hornSrc idx) b
            let hcT := isColimit_presheafTensor_obj (Φ.obj (sqPresheaf (hornIncl idx) h.hom)).obj (hornTgt idx) b
            have hhorn (s : (Φ.obj (sqPresheaf (hornIncl idx) h.hom)).obj.obj b) :
                ∃ l : hornTgt idx ⟶ E', hornIncl idx ≫ l =
                  ({ app := fun _ ↦ TypeCat.ofHom fun σ ↦ (s, σ)
                     naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl } :
                    hornSrc idx ⟶ (presheafTensor (Φ.obj (sqPresheaf (hornIncl idx) h.hom)).obj (hornSrc idx)).obj b) ≫ u₁ ∧
                  l ≫ p' =
                  ({ app := fun _ ↦ TypeCat.ofHom fun σ ↦ (s, σ)
                     naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl } :
                    hornTgt idx ⟶ (presheafTensor (Φ.obj (sqPresheaf (hornIncl idx) h.hom)).obj (hornTgt idx)).obj b) ≫ v₁ := by
              have : HasLiftingProperty (hornIncl idx) p' :=
                hp' _ (SSet.modelCategoryQuillen.horn_ι_mem_J (idx.down.1 + 1) idx.down.2)
              have hcsq : CommSq
                  (({ app := fun _ ↦ TypeCat.ofHom fun σ ↦ (s, σ)
                      naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl } :
                    hornSrc idx ⟶ (presheafTensor (Φ.obj (sqPresheaf (hornIncl idx) h.hom)).obj (hornSrc idx)).obj b) ≫ u₁)
                  (hornIncl idx) p'
                  (({ app := fun _ ↦ TypeCat.ofHom fun σ ↦ (s, σ)
                      naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl } :
                    hornTgt idx ⟶ (presheafTensor (Φ.obj (sqPresheaf (hornIncl idx) h.hom)).obj (hornTgt idx)).obj b) ≫ v₁) :=
                ⟨by rw [Category.assoc, hsq₁.w, ← Category.assoc, ← Category.assoc]; rfl⟩
              exact ⟨hcsq.lift, hcsq.fac_left, hcsq.fac_right⟩
            let ell := hcT.desc (Cofan.mk E' fun s ↦ (hhorn s).choose)
            refine ⟨⟨ell, hcS.hom_ext fun ⟨s⟩ ↦ ?_, hcT.hom_ext fun ⟨s⟩ ↦ ?_⟩⟩
            · change _ ≫ (presheafTensorMapRight _ (hornIncl idx)).app b ≫ ell = _ ≫ u₁
              have hfac : ({ app := fun _ ↦ TypeCat.ofHom fun σ ↦ (s, σ)
                             naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl } :
                  hornSrc idx ⟶ (presheafTensor (Φ.obj (sqPresheaf (hornIncl idx) h.hom)).obj (hornSrc idx)).obj b) ≫
                  (presheafTensorMapRight _ (hornIncl idx)).app b =
                  hornIncl idx ≫ ({ app := fun _ ↦ TypeCat.ofHom fun σ ↦ (s, σ)
                                    naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl } :
                    hornTgt idx ⟶ (presheafTensor (Φ.obj (sqPresheaf (hornIncl idx) h.hom)).obj (hornTgt idx)).obj b) := rfl
              refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ell) hfac).trans ?_)
              refine (Category.assoc _ _ _).trans
                ((congrArg (hornIncl idx ≫ ·) (hcT.fac _ ⟨s⟩)).trans ?_)
              exact (hhorn s).choose_spec.1
            · change _ ≫ ell ≫ p' = _ ≫ v₁
              rw [← Category.assoc, hcT.fac]
              exact (hhorn s).choose_spec.2
          have hsq_idx (idx : HornIdx.{u}) :
              CommSq ((Limits.Sigma.ι (fun j : HornIdx.{u} ↦
                  presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornSrc j)) idx).app b ≫ u₀)
                ((presheafTensorMapRight _ (hornIncl idx)).app b) p'
                ((Limits.Sigma.ι (fun j : HornIdx.{u} ↦
                  presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornTgt j)) idx).app b ≫ v₀) :=
            ⟨by
              rw [Category.assoc, hsq₀.w, ← Category.assoc]
              have h1 := NatTrans.congr_app
                (Limits.Sigma.ι_map (fun j : HornIdx.{u} ↦
                  presheafTensorMapRight (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornIncl j)) idx) b
              exact congrArg (· ≫ v₀) h1⟩
          let cocE : Cocone (Discrete.functor (fun idx : HornIdx.{u} ↦
              presheafTensor (Φ.obj (sqPresheaf (hornIncl idx) h.hom)).obj (hornTgt idx)) ⋙
              (evaluation Bᵒᵖ SSet.{u}).obj b) :=
            discreteCompCocone ((evaluation Bᵒᵖ SSet.{u}).obj b) E' fun idx : HornIdx.{u} ↦
              (hsq_idx idx).lift
          let ell := hcopT.desc cocE
          refine ⟨⟨ell, hcopS.hom_ext fun ⟨idx⟩ ↦ ?_, hcopT.hom_ext fun ⟨idx⟩ ↦ ?_⟩⟩
          · have h1 := NatTrans.congr_app
              (Limits.Sigma.ι_map (fun j : HornIdx.{u} ↦
                presheafTensorMapRight (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornIncl j)) idx) b
            change (Limits.Sigma.ι (fun j : HornIdx.{u} ↦
              presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornSrc j)) idx).app b ≫
              incl_B.app b ≫ ell = _
            rw [← Category.assoc]
            have h1' : (Limits.Sigma.ι (fun j : HornIdx.{u} ↦
                presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornSrc j)) idx).app b ≫
                incl_B.app b =
                (presheafTensorMapRight (Φ.obj (sqPresheaf (hornIncl idx) h.hom)).obj (hornIncl idx)).app b ≫
                (Limits.Sigma.ι (fun j : HornIdx.{u} ↦
                  presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornTgt j)) idx).app b := h1
            rw [h1', Category.assoc]
            have hfac : (Limits.Sigma.ι (fun j : HornIdx.{u} ↦
                presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornTgt j)) idx).app b ≫
                ell = (hsq_idx idx).lift := hcopT.fac cocE ⟨idx⟩
            rw [hfac, (hsq_idx idx).fac_left]; rfl
          · change (Limits.Sigma.ι (fun j : HornIdx.{u} ↦
              presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornTgt j)) idx).app b ≫
              ell ≫ p' = _
            rw [← Category.assoc]
            have hfac : (Limits.Sigma.ι (fun j : HornIdx.{u} ↦
                presheafTensor (Φ.obj (sqPresheaf (hornIncl j) h.hom)).obj (hornTgt j)) idx).app b ≫
                ell = (hsq_idx idx).lift := hcopT.fac cocE ⟨idx⟩
            rw [hfac, (hsq_idx idx).fac_right]; rfl
        refine ⟨fun {u₀ v₀} hsq₀ ↦ ⟨?_⟩⟩
        have hcsq : CommSq (ev_B.app b ≫ u₀) (incl_B.app b) p'
            ((pushout.inl incl_B ev_B).app b ≫ v₀) :=
          ⟨by rw [Category.assoc, hsq₀.w, ← Category.assoc, ← hpo_b.w, Category.assoc]⟩
        refine ⟨⟨hpo_b.desc hcsq.lift u₀ hcsq.fac_left, hpo_b.inr_desc _ _ _,
          hpo_b.hom_ext (by rw [hpo_b.inl_desc_assoc, hcsq.fac_right])
            (by rw [hpo_b.inr_desc_assoc, hsq₀.w])⟩⟩
      -- Compare `Φs.map (arrowHornStepInl h)` with `(sSheafify B).map u_B` via the pushout iso!
      have hpo₁ := (IsPushout.of_hasPushout (arrowHornIncl h) (arrowHornEvLeft h)).map Φs
      have hpo₂ := (IsPushout.of_hasPushout incl_B ev_B).map (sSheafify B)
      let eL : (sSheafify B).obj ((sShvToPSh B).obj (Φs.obj h.left)) ≅ Φs.obj h.left :=
        asIso ((sSheafifyAdjunction B).counit.app (Φs.obj h.left))
      have hev_comm : (sSheafify B).map ev_B ≫ eL.hom = hS_iso.inv ≫ Φs.map (arrowHornEvLeft h) := by
        dsimp only [ev_B, eL]
        exact ((sSheafifyAdjunction B).homEquiv_symm_apply _ _ _).symm.trans
          (Equiv.symm_apply_apply ((sSheafifyAdjunction B).homEquiv S_B (Φs.obj h.left)) _)
      let ePo : Φs.obj (arrowHornStepObj h) ≅ (sSheafify B).obj P_po :=
        { hom := hpo₁.desc
            (hT_iso.hom ≫ (sSheafify B).map (pushout.inl incl_B ev_B))
            (eL.inv ≫ (sSheafify B).map u_B)
            (by
              rw [← Category.assoc, hnat_ST, Category.assoc, hpo₂.w, ← Category.assoc]
              have hL : hS_iso.hom ≫ (sSheafify B).map ev_B =
                  Φs.map (arrowHornEvLeft h) ≫ eL.inv := by
                rw [Iso.eq_comp_inv, Category.assoc, hev_comm, Iso.hom_inv_id_assoc]
              rw [hL, Category.assoc])
          inv := hpo₂.desc
            (hT_iso.inv ≫ Φs.map (pushout.inl _ _))
            (eL.hom ≫ Φs.map (arrowHornStepInl h))
            (by
              rw [← Category.assoc]
              have hnat' : (sSheafify B).map incl_B ≫ hT_iso.inv =
                  hS_iso.inv ≫ Φs.map (arrowHornIncl h) := by
                rw [Iso.comp_inv_eq, Category.assoc, hnat_ST, Iso.inv_hom_id_assoc]
              rw [hnat', Category.assoc, hpo₁.w, ← Category.assoc, ← hev_comm, Category.assoc])
          hom_inv_id := hpo₁.hom_ext
            (by rw [hpo₁.inl_desc_assoc, Category.assoc, hpo₂.inl_desc, Iso.hom_inv_id_assoc,
              Category.comp_id])
            (by rw [hpo₁.inr_desc_assoc, Category.assoc, hpo₂.inr_desc, Iso.inv_hom_id_assoc,
              Category.comp_id])
          inv_hom_id := hpo₂.hom_ext
            (by rw [hpo₂.inl_desc_assoc, Category.assoc, hpo₁.inl_desc, Iso.inv_hom_id_assoc,
              Category.comp_id])
            (by rw [hpo₂.inr_desc_assoc, Category.assoc, hpo₁.inr_desc, Iso.hom_inv_id_assoc,
              Category.comp_id]) }
      have htri : Φs.map (arrowHornStepInl h) ≫ ePo.hom = eL.inv ≫ (sSheafify B).map u_B :=
        hpo₁.inr_desc _ _ _
      have hsheaf_uB : (localEquivalences JB) ((sShvToPSh B).map ((sSheafify B).map u_B)) :=
        isLocalEquivalence_sSheafify_map u_B hu_B_weq
      have heL_weq : (localEquivalences JB) ((sShvToPSh B).map eL.inv) := by
        have : IsIso eL.inv := eL.isIso_inv
        exact isomorphisms_le_localEquivalences JB _ (show IsIso _ from Functor.map_isIso _ _)
      have hePo_weq : (localEquivalences JB) ((sShvToPSh B).map ePo.hom) := by
        have : IsIso ePo.hom := ePo.isIso_hom
        exact isomorphisms_le_localEquivalences JB _ (show IsIso _ from Functor.map_isIso _ _)
      have hcomp : (localEquivalences JB)
          ((sShvToPSh B).map (Φs.map (arrowHornStepInl h)) ≫ (sShvToPSh B).map ePo.hom) := by
        have hcomp_eq : (sShvToPSh B).map (Φs.map (arrowHornStepInl h)) ≫ (sShvToPSh B).map ePo.hom =
            (sShvToPSh B).map eL.inv ≫ (sShvToPSh B).map ((sSheafify B).map u_B) := by
          rw [← (sShvToPSh B).map_comp, htri, (sShvToPSh B).map_comp]
        rw [hcomp_eq]
        exact (localEquivalences JB).comp_mem _ _ heL_weq hsheaf_uB
      exact (localEquivalences JB).of_postcomp _ _ hePo_weq hcomp
    -- Now pass to the `ℕ`-colimit `arrowHornColim g`!
    let D_psh : ℕ ⥤ (Bᵒᵖ ⥤ SSet.{u}) := arrowHornChain g ⋙ Φs ⋙ sShvToPSh B
    have hD_trans (r : ℕ) : (localEquivalences JB) (D_psh.map (homOfLE (Nat.le_succ r))) := by
      have hmap : (arrowHornChain g).map (homOfLE (Nat.le_succ r)) =
          arrowHornStageInl g r := by
        change seqMap (fun k ↦ (arrowHornStage g k).1) (fun k ↦ arrowHornStageInl g k)
          (Nat.le_succ_of_le (le_refl r)) = _
        rw [seqMap_succ _ _ (le_refl r), seqMap_refl, Category.id_comp]
      have hmap' : D_psh.map (homOfLE (Nat.le_succ r)) =
          (sShvToPSh B).map (Φs.map (arrowHornStageInl g r)) :=
        congrArg (fun φ ↦ (sShvToPSh B).map (Φs.map φ)) hmap
      rw [hmap']
      exact hstep (arrowHornStageArrow g r)
    have hD_map : ∀ {r₁ r₂ : ℕ} (h : r₁ ≤ r₂), (localEquivalences JB) (D_psh.map (homOfLE h)) := by
      intro r₁ r₂ h
      induction h with
      | refl =>
        change (localEquivalences JB) (D_psh.map (𝟙 r₁))
        rw [D_psh.map_id]
        exact isomorphisms_le_localEquivalences JB _ (inferInstanceAs (IsIso (𝟙 _)))
      | @step k hk ih =>
        have hk' : r₁ ≤ k := hk
        have hcomp : D_psh.map (homOfLE (Nat.le_succ_of_le hk')) =
            D_psh.map (homOfLE hk') ≫ D_psh.map (homOfLE (Nat.le_succ k)) := by
          rw [← D_psh.map_comp]; rfl
        rw [hcomp]
        exact (localEquivalences JB).comp_mem _ _ ih (hD_trans k)
    have hcol_psh : IsLocalEquivalence JB (colimit.ι D_psh 0) := by
      let downN : AsSmall.{u} ℕ ⥤ ℕ := AsSmall.down
      let uD : AsSmall.{u} ℕ ⥤ (Bᵒᵖ ⥤ SSet.{u}) := downN ⋙ D_psh
      let constD : AsSmall.{u} ℕ ⥤ (Bᵒᵖ ⥤ SSet.{u}) :=
        (Functor.const (AsSmall.{u} ℕ)).obj (D_psh.obj 0)
      let τ : constD ⟶ uD :=
        { app := fun r ↦ D_psh.map (homOfLE (Nat.zero_le (downN.obj r)))
          naturality := fun r₁ r₂ h ↦ by
            change 𝟙 (D_psh.obj 0) ≫ D_psh.map (homOfLE (Nat.zero_le (downN.obj r₂))) =
              D_psh.map (homOfLE (Nat.zero_le (downN.obj r₁))) ≫ D_psh.map (downN.map h)
            rw [Category.id_comp, ← D_psh.map_comp]; rfl }
      let cConst : Cocone constD :=
        { pt := D_psh.obj 0
          ι := { app := fun _ ↦ 𝟙 (D_psh.obj 0)
                 naturality := fun _ _ _ ↦ by
                   change 𝟙 (D_psh.obj 0) ≫ 𝟙 (D_psh.obj 0) = 𝟙 (D_psh.obj 0) ≫ 𝟙 (D_psh.obj 0)
                   rfl } }
      have hc₁ : IsColimit cConst :=
        { desc := fun s ↦ s.ι.app (AsSmall.up.obj 0)
          fac := fun s r ↦ by
            have hw := s.w (AsSmall.up.map (homOfLE (Nat.zero_le (downN.obj r))))
            change 𝟙 (D_psh.obj 0) ≫ s.ι.app r = s.ι.app (AsSmall.up.obj 0) at hw
            change 𝟙 (D_psh.obj 0) ≫ s.ι.app (AsSmall.up.obj 0) = s.ι.app r
            rw [Category.id_comp] at hw ⊢
            exact hw.symm
          uniq := fun s m hm ↦ by
            have h0 := hm (AsSmall.up.obj 0)
            change 𝟙 (D_psh.obj 0) ≫ m = s.ι.app (AsSmall.up.obj 0) at h0
            rwa [Category.id_comp] at h0 }
      let cD : Cocone uD := (colimit.cocone D_psh).whisker downN
      have hc₂ : IsColimit cD :=
        (IsColimit.whiskerEquivalenceEquiv (AsSmall.equiv (C := ℕ)).symm)
          (colimit.isColimit D_psh)
      have hinst := (localEquivalences_isStableUnderFilteredColimits JB).isStableUnderColimitsOfShape
        (AsSmall.{u} ℕ)
      exact hinst.condition constD uD cConst cD hc₁ hc₂ τ (fun r ↦ hD_map (Nat.zero_le (downN.obj r)))
        (colimit.ι D_psh 0)
        (fun r ↦ by
          change 𝟙 _ ≫ colimit.ι D_psh 0 =
            D_psh.map (homOfLE (Nat.zero_le (downN.obj r))) ≫ colimit.ι D_psh (downN.obj r)
          rw [colimit.w, Category.id_comp])
    have : PreservesColimitsOfSize.{0, 0} Φs := by
      dsimp only [Φs, boolLocSimplicial, simplicialLift]
      have : PreservesColimitsOfSize.{0, 0} Φ := preservesColimitsOfSize_shrink.{0, u, 0, u} Φ
      have : PreservesColimitsOfSize.{0, 0} ((Functor.whiskeringRight SimplexCategoryᵒᵖ
          (Pᵒᵖ ⥤ Type u) (Sheaf JB (Type u))).obj Φ) :=
        { preservesColimitsOfShape := fun {J} _ ↦ ⟨fun {F} ↦ ⟨fun {c} hc ↦ ⟨by
            apply evaluationJointlyReflectsColimits
            intro n
            exact isColimitOfPreserves Φ (isColimitOfPreserves ((evaluation _ _).obj n) hc)⟩⟩⟩ }
      exact inferInstance
    have : PreservesColimitsOfSize.{0, 0} (sSheafify B) :=
      preservesColimitsOfSize_shrink.{0, u, 0, u} (sSheafify B)
    let hc₁ := isColimitOfPreserves Φs (colimit.isColimit (arrowHornChain g))
    let hc₂ := isColimitOfPreserves (sSheafify B) (colimit.isColimit D_psh)
    let eR (r : ℕ) : (sSheafify B).obj (D_psh.obj r) ≅ Φs.obj ((arrowHornChain g).obj r) :=
      asIso ((sSheafifyAdjunction B).counit.app (Φs.obj ((arrowHornChain g).obj r)))
    let coc₁ : Cocone (arrowHornChain g ⋙ Φs) :=
      { pt := (sSheafify B).obj (colimit D_psh)
        ι :=
          { app := fun r ↦ (eR r).inv ≫ (sSheafify B).map (colimit.ι D_psh r)
            naturality := fun r₁ r₂ h ↦ by
              change Φs.map ((arrowHornChain g).map h) ≫ (eR r₂).inv ≫ (sSheafify B).map (colimit.ι D_psh r₂) =
                ((eR r₁).inv ≫ (sSheafify B).map (colimit.ι D_psh r₁)) ≫ 𝟙 _
              rw [Category.comp_id, ← Category.assoc]
              have hnat : Φs.map ((arrowHornChain g).map h) ≫ (eR r₂).inv =
                  (eR r₁).inv ≫ (sSheafify B).map (D_psh.map h) := by
                rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
                exact ((sSheafifyAdjunction B).counit.naturality _).symm
              rw [hnat, Category.assoc, ← (sSheafify B).map_comp, colimit.w] } }
    let coc₂ : Cocone (D_psh ⋙ sSheafify B) :=
      { pt := Φs.obj (arrowHornColim g)
        ι :=
          { app := fun r ↦ (eR r).hom ≫ Φs.map (colimit.ι (arrowHornChain g) r)
            naturality := fun r₁ r₂ h ↦ by
              change (sSheafify B).map (D_psh.map h) ≫ (eR r₂).hom ≫ Φs.map (colimit.ι (arrowHornChain g) r₂) =
                ((eR r₁).hom ≫ Φs.map (colimit.ι (arrowHornChain g) r₁)) ≫ 𝟙 _
              rw [Category.comp_id, ← Category.assoc]
              have hnat : (sSheafify B).map (D_psh.map h) ≫ (eR r₂).hom =
                  (eR r₁).hom ≫ Φs.map ((arrowHornChain g).map h) :=
                (sSheafifyAdjunction B).counit.naturality _
              rw [hnat, Category.assoc, ← Φs.map_comp, colimit.w] } }
    let eCol : Φs.obj (arrowHornColim g) ≅ (sSheafify B).obj (colimit D_psh) :=
      { hom := hc₁.desc coc₁
        inv := hc₂.desc coc₂
        hom_inv_id := hc₁.hom_ext fun r ↦ by
          change Φs.map (colimit.ι (arrowHornChain g) r) ≫ hc₁.desc coc₁ ≫ hc₂.desc coc₂ =
            Φs.map (colimit.ι (arrowHornChain g) r) ≫ 𝟙 _
          rw [← Category.assoc]
          have hfac₁ : Φs.map (colimit.ι (arrowHornChain g) r) ≫ hc₁.desc coc₁ =
              (eR r).inv ≫ (sSheafify B).map (colimit.ι D_psh r) := hc₁.fac coc₁ r
          have hfac₂ : (sSheafify B).map (colimit.ι D_psh r) ≫ hc₂.desc coc₂ =
              (eR r).hom ≫ Φs.map (colimit.ι (arrowHornChain g) r) := hc₂.fac coc₂ r
          rw [hfac₁, Category.assoc, hfac₂, Iso.inv_hom_id_assoc, Category.comp_id]
        inv_hom_id := hc₂.hom_ext fun r ↦ by
          change (sSheafify B).map (colimit.ι D_psh r) ≫ hc₂.desc coc₂ ≫ hc₁.desc coc₁ =
            (sSheafify B).map (colimit.ι D_psh r) ≫ 𝟙 _
          rw [← Category.assoc]
          have hfac₂ : (sSheafify B).map (colimit.ι D_psh r) ≫ hc₂.desc coc₂ =
              (eR r).hom ≫ Φs.map (colimit.ι (arrowHornChain g) r) := hc₂.fac coc₂ r
          have hfac₁ : Φs.map (colimit.ι (arrowHornChain g) r) ≫ hc₁.desc coc₁ =
              (eR r).inv ≫ (sSheafify B).map (colimit.ι D_psh r) := hc₁.fac coc₁ r
          rw [hfac₂, Category.assoc, hfac₁, Iso.hom_inv_id_assoc, Category.comp_id] }
    have htri : Φs.map (arrowHornInfIncl g) ≫ eCol.hom =
        (eR 0).inv ≫ (sSheafify B).map (colimit.ι D_psh 0) :=
      hc₁.fac coc₁ 0
    have hsheaf_col : (localEquivalences JB)
        ((sShvToPSh B).map ((sSheafify B).map (colimit.ι D_psh 0))) :=
      isLocalEquivalence_sSheafify_map (colimit.ι D_psh 0) hcol_psh
    have heR_weq : (localEquivalences JB) ((sShvToPSh B).map (eR 0).inv) := by
      have : IsIso (eR 0).inv := (eR 0).isIso_inv
      exact isomorphisms_le_localEquivalences JB _ (show IsIso _ from Functor.map_isIso _ _)
    have heCol_weq : (localEquivalences JB) ((sShvToPSh B).map eCol.hom) := by
      have : IsIso eCol.hom := eCol.isIso_hom
      exact isomorphisms_le_localEquivalences JB _ (show IsIso _ from Functor.map_isIso _ _)
    have hcomp : (localEquivalences JB)
        ((sShvToPSh B).map (Φs.map (arrowHornInfIncl g)) ≫ (sShvToPSh B).map eCol.hom) := by
      have hcomp_eq : (sShvToPSh B).map (Φs.map (arrowHornInfIncl g)) ≫ (sShvToPSh B).map eCol.hom =
          (sShvToPSh B).map (eR 0).inv ≫ (sShvToPSh B).map ((sSheafify B).map (colimit.ι D_psh 0)) := by
        change (sShvToPSh B).map (Φs.map (colimit.ι (arrowHornChain g) 0)) ≫ (sShvToPSh B).map eCol.hom = _
        have htri' : Φs.map (colimit.ι (arrowHornChain g) 0) ≫ eCol.hom =
            (eR 0).inv ≫ (sSheafify B).map (colimit.ι D_psh 0) := htri
        rw [← (sShvToPSh B).map_comp, htri', (sShvToPSh B).map_comp]
      rw [hcomp_eq]
      exact (localEquivalences JB).comp_mem _ _ heR_weq hsheaf_col
    exact (localEquivalences JB).of_postcomp _ _ heCol_weq hcomp
  -- Now factor `G → G_inf` and `F --j--> E --p--> G_inf` via `arrowHornInf`!
  have hTopKan : (⊤_ SSet.{u}).KanComplex := by
    have h1 : terminal.from (⊤_ SSet.{u}) = 𝟙 (⊤_ SSet.{u}) := terminal.hom_ext _ _
    refine ⟨?_⟩
    rw [h1]
    exact MorphismProperty.id_mem _ _
  let G_inf := arrowHornColim (Arrow.mk (terminal.from G))
  let iG : G ⟶ G_inf := arrowHornInfIncl (Arrow.mk (terminal.from G))
  let E := arrowHornColim (Arrow.mk (f ≫ iG))
  let j : F ⟶ E := arrowHornInfIncl (Arrow.mk (f ≫ iG))
  let p : E ⟶ G_inf := arrowHornInfProj (Arrow.mk (f ≫ iG))
  have hG_kan (c : Pᵒᵖ) : (G_inf.obj c).KanComplex := by
    let : Fibration ((arrowHornInfProj (Arrow.mk (terminal.from G))).app c) :=
      fibration_arrowHornInfProj _ c
    let hlim := isLimitOfPreserves ((evaluation Pᵒᵖ SSet.{u}).obj c) terminalIsTerminal
    have hterm : IsTerminal ((⊤_ (Pᵒᵖ ⥤ SSet.{u})).obj c) :=
      IsTerminal.ofUniqueHom
        (fun Y ↦ hlim.lift { pt := Y, π := { app := fun j ↦ j.as.elim, naturality := fun j ↦ j.as.elim } })
        (fun Y m ↦ hlim.uniq { pt := Y, π := { app := fun j ↦ j.as.elim, naturality := fun j ↦ j.as.elim } }
          m (fun j ↦ j.as.elim))
    let eT : ((⊤_ (Pᵒᵖ ⥤ SSet.{u})).obj c) ≅ ⊤_ SSet.{u} :=
      hterm.uniqueUpToIso terminalIsTerminal
    have hcomp : (arrowHornInfProj (Arrow.mk (terminal.from G))).app c ≫ eT.hom =
        terminal.from _ := Subsingleton.elim _ _
    let : Fibration eT.hom := inferInstance
    have : Fibration (terminal.from (G_inf.obj c)) := by
      rw [← hcomp]; exact inferInstance
    exact isFibrant_of_fibration (terminal.from _)
  have hp_fib (c : Pᵒᵖ) : Fibration (p.app c) := fibration_arrowHornInfProj _ c
  have hE_kan (c : Pᵒᵖ) : (E.obj c).KanComplex := by
    let : (G_inf.obj c).KanComplex := hG_kan c
    let : Fibration (p.app c) := hp_fib c
    exact isFibrant_of_fibration (p.app c)
  -- Show `Φs` sends pointwise Kan fibrations to pointwise Kan fibrations, and pointwise Kan complexes
  -- to pointwise Kan complexes!
  have hbool_fib : ∀ {X Y : Pᵒᵖ ⥤ SSet.{u}} (q : X ⟶ Y),
      (∀ c, Fibration (q.app c)) → ∀ b : B, Fibration (((sShvToPSh B).map (Φs.map q)).app (op b)) := by
    intro X Y q hq b
    apply fibration_of_localHornLifts (Φs.map q) _ b
    intro b' n k u v hsq
    have hsurj : Presheaf.IsLocallySurjective K (liftToSq (SSet.horn (n + 1) k).ι q) := by
      rw [isLocallySurjective_liftToSq_iff]
      intro c u₀ v₀ hsq₀
      refine K.superset_covering ?_ (K.top_mem c)
      intro d g _
      have : Fibration (q.app (op d)) := hq (op d)
      have : HasLiftingProperty (SSet.horn (n + 1) k).ι (q.app (op d)) :=
        (SSet.modelCategoryQuillen.fibration_iff _).1 this _
          (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) k)
      have hcsq : CommSq (u₀ ≫ X.map g.op) (SSet.horn (n + 1) k).ι (q.app (op d))
          (v₀ ≫ Y.map g.op) :=
        ⟨by rw [Category.assoc, q.naturality g.op, ← Category.assoc, ← hsq₀, Category.assoc]⟩
      exact ⟨hcsq.lift, hcsq.fac_left, hcsq.fac_right⟩
    have hEpiΦ : Epi (Φ.map (liftToSq (SSet.horn (n + 1) k).ι q)) :=
      (isLocallySurjective_iff_epi_boolLoc K _).1 hsurj
    obtain ⟨eSq, heSq⟩ := exists_iso_sqPresheafComparison Φ (SSet.horn (n + 1) k).ι q
    have hEpiEval : Epi (evalLiftToSq (SSet.horn (n + 1) k).ι (Φs.map q)) := by
      have : Epi (homPresheafComparison Φ (Δ[n + 1] : SSet.{u}) X ≫
          evalLiftToSq (SSet.horn (n + 1) k).ι (Φs.map q)) := by
        change Epi (homPresheafComparison Φ (Δ[n + 1] : SSet.{u}) X ≫
          evalLiftToSq (SSet.horn (n + 1) k).ι ((simplicialLift Φ).map q))
        rw [← heSq]; infer_instance
      exact epi_of_epi_fac (show homPresheafComparison Φ (Δ[n + 1] : SSet.{u}) X ≫
        evalLiftToSq (SSet.horn (n + 1) k).ι (Φs.map q) = _ from rfl)
    obtain ⟨l, hl⟩ := surjective_app_of_epi (evalLiftToSq (SSet.horn (n + 1) k).ι (Φs.map q)) b'
      ⟨⟨u, v⟩, hsq⟩
    let l' : (Δ[n + 1] : SSet.{u}) ⟶ ((sShvToPSh B).obj (Φs.obj X)).obj (op b') := l
    have hl₁ : (SSet.horn (n + 1) k).ι ≫ l' = u := congrArg (fun t ↦ t.1.1) hl
    have hl₂ : l' ≫ ((sShvToPSh B).map (Φs.map q)).app (op b') = v := congrArg (fun t ↦ t.1.2) hl
    refine JB.superset_covering ?_ (JB.top_mem b')
    intro w g _
    refine ⟨l' ≫ ((sShvToPSh B).obj (Φs.obj X)).map g.op, ?_, ?_⟩
    · rw [← Category.assoc, hl₁]
    · rw [Category.assoc, ((sShvToPSh B).map (Φs.map q)).naturality g.op, ← Category.assoc, hl₂]
  have hΦG_kan (b : Bᵒᵖ) : (((sShvToPSh B).obj (Φs.obj G_inf)).obj b).KanComplex := by
    have hfib_t := hbool_fib (terminal.from G_inf)
      (fun c ↦ by
        let : (G_inf.obj c).KanComplex := hG_kan c
        let hlim := isLimitOfPreserves ((evaluation Pᵒᵖ SSet.{u}).obj c) terminalIsTerminal
        have hterm : IsTerminal ((⊤_ (Pᵒᵖ ⥤ SSet.{u})).obj c) :=
          IsTerminal.ofUniqueHom
            (fun Y ↦ hlim.lift { pt := Y, π := { app := fun j ↦ j.as.elim, naturality := fun j ↦ j.as.elim } })
            (fun Y m ↦ hlim.uniq { pt := Y, π := { app := fun j ↦ j.as.elim, naturality := fun j ↦ j.as.elim } }
              m (fun j ↦ j.as.elim))
        let eT : ((⊤_ (Pᵒᵖ ⥤ SSet.{u})).obj c) ≅ ⊤_ SSet.{u} :=
          hterm.uniqueUpToIso terminalIsTerminal
        have hcomp : (terminal.from G_inf).app c = terminal.from (G_inf.obj c) ≫ eT.inv :=
          hterm.hom_ext _ _
        rw [hcomp]
        have : Fibration (terminal.from (G_inf.obj c)) := inferInstance
        have : Fibration eT.inv := by
          rw [SSet.modelCategoryQuillen.fibration_iff]
          exact MorphismProperty.of_isIso _ _
        infer_instance) b.unop
    let hlim := isLimitOfPreserves ((evaluation Bᵒᵖ SSet.{u}).obj b)
        (isLimitOfPreserves (sShvToPSh B) (isLimitOfPreserves Φs terminalIsTerminal))
    have hterm : IsTerminal (((sShvToPSh B).obj (Φs.obj (⊤_ (Pᵒᵖ ⥤ SSet.{u})))).obj b) :=
      IsTerminal.ofUniqueHom
        (fun Y ↦ hlim.lift { pt := Y, π := { app := fun j ↦ j.as.elim, naturality := fun j ↦ j.as.elim } })
        (fun Y m ↦ hlim.uniq { pt := Y, π := { app := fun j ↦ j.as.elim, naturality := fun j ↦ j.as.elim } }
          m (fun j ↦ j.as.elim))
    let eT : (((sShvToPSh B).obj (Φs.obj (⊤_ (Pᵒᵖ ⥤ SSet.{u})))).obj b) ≅ ⊤_ SSet.{u} :=
      hterm.uniqueUpToIso terminalIsTerminal
    have hcomp : (((sShvToPSh B).map (Φs.map (terminal.from G_inf))).app b) ≫ eT.hom =
        terminal.from _ := Subsingleton.elim _ _
    let : Fibration (((sShvToPSh B).map (Φs.map (terminal.from G_inf))).app b) := hfib_t
    let : Fibration eT.hom := by
      rw [SSet.modelCategoryQuillen.fibration_iff]
      exact MorphismProperty.of_isIso _ _
    have : Fibration (terminal.from (((sShvToPSh B).obj (Φs.obj G_inf)).obj b)) := by
      rw [← hcomp]; exact inferInstance
    exact isFibrant_of_fibration (terminal.from _)
  have hΦp_fib (b : Bᵒᵖ) : Fibration (((sShvToPSh B).map (Φs.map p)).app b) :=
    hbool_fib p hp_fib b.unop
  have hΦE_kan (b : Bᵒᵖ) : (((sShvToPSh B).obj (Φs.obj E)).obj b).KanComplex := by
    let : (((sShvToPSh B).obj (Φs.obj G_inf)).obj b).KanComplex := hΦG_kan b
    let : Fibration (((sShvToPSh B).map (Φs.map p)).app b) := hΦp_fib b
    exact isFibrant_of_fibration (((sShvToPSh B).map (Φs.map p)).app b)
  -- Equivalence on `p : E ⟶ G_inf`!
  have hp_iff : IsLocalEquivalence K p ↔
      IsLocalEquivalence JB ((sShvToPSh B).map (Φs.map p)) := by
    rw [isLocalEquivalence_iff_hasLocalSimplicialLifts K p hE_kan hG_kan hp_fib,
      isLocalEquivalence_iff_hasLocalSimplicialLifts JB ((sShvToPSh B).map (Φs.map p))
        hΦE_kan hΦG_kan hΦp_fib]
    constructor
    · intro hp_loc b n u v hsq
      have hsurj : Presheaf.IsLocallySurjective K (liftToSq (SSet.boundary n).ι p) :=
        (isLocallySurjective_liftToSq_iff K (SSet.boundary n).ι p).2 (fun c u' v' h' ↦ hp_loc c n u' v' h')
      have hEpiΦ : Epi (Φ.map (liftToSq (SSet.boundary n).ι p)) :=
        (isLocallySurjective_iff_epi_boolLoc K _).1 hsurj
      obtain ⟨eSq, heSq⟩ := exists_iso_sqPresheafComparison Φ (SSet.boundary n).ι p
      have hEpiEval : Epi (evalLiftToSq (SSet.boundary n).ι (Φs.map p)) := by
        have : Epi (homPresheafComparison Φ (Δ[n] : SSet.{u}) E ≫
            evalLiftToSq (SSet.boundary n).ι (Φs.map p)) := by
          change Epi (homPresheafComparison Φ (Δ[n] : SSet.{u}) E ≫
            evalLiftToSq (SSet.boundary n).ι ((simplicialLift Φ).map p))
          rw [← heSq]; infer_instance
        exact epi_of_epi_fac (show homPresheafComparison Φ (Δ[n] : SSet.{u}) E ≫
          evalLiftToSq (SSet.boundary n).ι (Φs.map p) = _ from rfl)
      obtain ⟨l, hl⟩ := surjective_app_of_epi (evalLiftToSq (SSet.boundary n).ι (Φs.map p)) b
        ⟨⟨u, v⟩, hsq⟩
      let l' : (Δ[n] : SSet.{u}) ⟶ ((sShvToPSh B).obj (Φs.obj E)).obj (op b) := l
      have hl₁ : (SSet.boundary n).ι ≫ l' = u := congrArg (fun t ↦ t.1.1) hl
      have hl₂ : l' ≫ ((sShvToPSh B).map (Φs.map p)).app (op b) = v := congrArg (fun t ↦ t.1.2) hl
      refine JB.superset_covering ?_ (JB.top_mem b)
      intro w g _
      refine ⟨l' ≫ ((sShvToPSh B).obj (Φs.obj E)).map g.op, ?_, ?_⟩
      · rw [← Category.assoc, hl₁]
      · rw [Category.assoc, ((sShvToPSh B).map (Φs.map p)).naturality g.op, ← Category.assoc, hl₂]
    · intro hΦp_loc c n u v hsq
      have hloc_eval : Presheaf.IsLocallySurjective JB
          (liftToSq (SSet.boundary n).ι ((sShvToPSh B).map (Φs.map p))) :=
        (isLocallySurjective_liftToSq_iff JB (SSet.boundary n).ι _).2
          (fun b u' v' h' ↦ hΦp_loc b n u' v' h')
      have : Sheaf.IsLocallySurjective (evalLiftToSq (SSet.boundary n).ι (Φs.map p)) :=
        (Sheaf.isLocallySurjective_sheafToPresheaf_map_iff _).1 hloc_eval
      have hEpiEval : Epi (evalLiftToSq (SSet.boundary n).ι (Φs.map p)) :=
        Sheaf.epi_of_isLocallySurjective _
      obtain ⟨eSq, heSq⟩ := exists_iso_sqPresheafComparison Φ (SSet.boundary n).ι p
      have hEpiΦ : Epi (Φ.map (liftToSq (SSet.boundary n).ι p)) := by
        have h1 : Epi (Φ.map (liftToSq (SSet.boundary n).ι p) ≫ eSq.hom) := by
          rw [heSq]
          have : IsIso (homPresheafComparison Φ (Δ[n] : SSet.{u}) E) := inferInstance
          have : Epi (homPresheafComparison Φ (Δ[n] : SSet.{u}) E) := inferInstance
          have : Epi (evalLiftToSq (SSet.boundary n).ι ((simplicialLift Φ).map p)) := hEpiEval
          exact epi_comp (homPresheafComparison Φ (Δ[n] : SSet.{u}) E)
            (evalLiftToSq (SSet.boundary n).ι ((simplicialLift Φ).map p))
        have h2 : Epi ((Φ.map (liftToSq (SSet.boundary n).ι p) ≫ eSq.hom) ≫ eSq.inv) :=
          epi_comp _ _
        simpa using h2
      have hsurj : Presheaf.IsLocallySurjective K (liftToSq (SSet.boundary n).ι p) :=
        (isLocallySurjective_iff_epi_boolLoc K _).2 hEpiΦ
      exact (isLocallySurjective_liftToSq_iff K (SSet.boundary n).ι p).1 hsurj c u v hsq
  -- Conclude for `f` by 2-out-of-3 on `f ≫ iG = j ≫ p`!
  have hfac : f ≫ iG = j ≫ p := (arrowHornInf_fac (Arrow.mk (f ≫ iG))).symm
  have hiG_K : (localEquivalences K) iG :=
    diagramWeakEquivalences_le_localEquivalences K iG
      fun c ↦ ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
        (anodyne_arrowHornInfIncl _ c)).2
  have hj_K : (localEquivalences K) j :=
    diagramWeakEquivalences_le_localEquivalences K j
      fun c ↦ ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
        (anodyne_arrowHornInfIncl _ c)).2
  have hiG_B : (localEquivalences JB) ((sShvToPSh B).map (Φs.map iG)) := hbool_incl _
  have hj_B : (localEquivalences JB) ((sShvToPSh B).map (Φs.map j)) := hbool_incl _
  have hfac_B : (sShvToPSh B).map (Φs.map f) ≫ (sShvToPSh B).map (Φs.map iG) =
      (sShvToPSh B).map (Φs.map j) ≫ (sShvToPSh B).map (Φs.map p) := by
    rw [← (sShvToPSh B).map_comp, ← Φs.map_comp, hfac, Φs.map_comp, (sShvToPSh B).map_comp]
  constructor
  · intro hf
    have hjp : IsLocalEquivalence K (j ≫ p) := by
      rw [← hfac]; exact (localEquivalences K).comp_mem _ _ hf hiG_K
    have hpK : IsLocalEquivalence K p := (localEquivalences K).of_precomp j p hj_K hjp
    have hpB : IsLocalEquivalence JB ((sShvToPSh B).map (Φs.map p)) := hp_iff.1 hpK
    have hfiG_B : IsLocalEquivalence JB
        ((sShvToPSh B).map (Φs.map f) ≫ (sShvToPSh B).map (Φs.map iG)) := by
      rw [hfac_B]; exact (localEquivalences JB).comp_mem _ _ hj_B hpB
    exact (localEquivalences JB).of_postcomp _ _ hiG_B hfiG_B
  · intro hfB
    have hjpB : IsLocalEquivalence JB
        ((sShvToPSh B).map (Φs.map j) ≫ (sShvToPSh B).map (Φs.map p)) := by
      rw [← hfac_B]; exact (localEquivalences JB).comp_mem _ _ hfB hiG_B
    have hpB : IsLocalEquivalence JB ((sShvToPSh B).map (Φs.map p)) :=
      (localEquivalences JB).of_precomp _ _ hj_B hjpB
    have hpK : IsLocalEquivalence K p := hp_iff.2 hpB
    have hfiG_K : IsLocalEquivalence K (f ≫ iG) := by
      rw [hfac]; exact (localEquivalences K).comp_mem _ _ hj_K hpK
    exact (localEquivalences K).of_postcomp f iG hiG_K hfiG_K

end MainEquivalences

end

end HigherToposTheory.LocalModelStructure
