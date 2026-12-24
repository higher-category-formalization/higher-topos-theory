module

public import HigherToposTheory.Chapter2.SimplicialCorrespondences
public import HigherToposTheory.Chapter2.JoyalBergnerComparison
public import HigherToposTheory.Chapter1.CoherentRealizationOpposite
public import HigherToposTheory.Chapter1.DiscreteSimplicialCategory
public import HigherToposTheory.Chapter1.DiscreteNerves
public import HigherToposTheory.Chapter1.SimplicialCategoryProducts
public import HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter1.SimplicialNerve
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter1.DiscreteSimplicialCategory
import HigherToposTheory.Chapter1.OrdinalThickeningEquivalence
import HigherToposTheory.Chapter2.OrdinalStraightening

/-!
# Simplicial bimodule collages, splitting over `[1]`, and coherent realization of fibers

Internal helper module for `HigherToposTheory.Chapter2.InftyCorrespondences` (HTT Remark 2.3.1.4).
-/

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed
open HomotopicalAlgebra MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd toUnit toUnit_unique)
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.InftyCorrespondencesInternal

noncomputable section

theorem sset_comp_app_eq {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (w : f ≫ g = h) {d : SimplexCategoryᵒᵖ} (x : X.obj d) :
    g.app d (f.app d x) = h.app d x := by
  rw [← w]; rfl

theorem pullback_app_eq {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {d : SimplexCategoryᵒᵖ} (z : (pullback f g).obj d) :
    f.app d ((pullback.fst f g).app d z) = g.app d ((pullback.snd f g).app d z) :=
  congrArg (fun k : pullback f g ⟶ Z ↦ k.app d z) (pullback.condition (f := f) (g := g))

theorem sset_naturality_apply {X Y : SSet.{u}} (f : X ⟶ Y)
    {d₁ d₂ : SimplexCategoryᵒᵖ} (θ : d₁ ⟶ d₂) (x : X.obj d₁) :
    f.app d₂ (X.map θ x) = Y.map θ (f.app d₁ x) :=
  ConcreteCategory.congr_hom (f.naturality θ) x

theorem sset_map_comp_apply {X : SSet.{u}} {d₁ d₂ d₃ : SimplexCategoryᵒᵖ}
    (θ₁ : d₁ ⟶ d₂) (θ₂ : d₂ ⟶ d₃) (x : X.obj d₁) :
    X.map (θ₁ ≫ θ₂) x = X.map θ₂ (X.map θ₁ x) :=
  ConcreteCategory.congr_hom (X.map_comp θ₁ θ₂) x

theorem sset_map_id_apply {X : SSet.{u}} {d : SimplexCategoryᵒᵖ} (x : X.obj d) :
    X.map (𝟙 d) x = x :=
  ConcreteCategory.congr_hom (X.map_id d) x

theorem simplicialNerveFunctor_map_app {C D : SmallSimplicialCategory.{u}}
    (F : C ⟶ D) {d : SimplexCategoryᵒᵖ} (σ : (simplicialNerveFunctor.obj C).obj d) :
    (simplicialNerveFunctor.map F).app d σ = σ ≫ F := rfl

/-- The discrete simplicial category `[1] = {0 → 1}` in universe `u`. -/
abbrev intervalCat : SmallSimplicialCategory.{u} :=
  discreteSimplicialCategory (Cat.of (ULift.{u} (Fin 2)))

/-- The coherent nerve of `[1]` is canonically isomorphic to `Δ[1]`. -/
def intervalNerveIso :
    simplicialNerveFunctor.obj intervalCat.{u} ≅ (Δ[1] : SSet.{u}) :=
  (discreteSimplicialNerveIso (ULift.{u} (Fin 2))).symm ≪≫ (SSet.stdSimplex.isoNerve 1).symm

/-- The empty simplicial set as a Kan complex. -/
theorem empty_kanComplex : ((⊥ : (𝟙_ SSet.{u}).Subcomplex) : SSet.{u}).KanComplex := by
  rw [SSet.KanComplex.iff]
  intro n i f _
  let j : Fin (n + 2) := if i = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj : j ≠ i := by
    dsimp only [j]
    split_ifs with hi
    · subst hi; intro h; have hv := congrArg Fin.val h; simp only [Fin.val_zero] at hv; omega
    · exact Ne.symm hi
  exact False.elim ((f j hj).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).property

/-- The object type of the simplicial bimodule collage of a simplicial presheaf
`P : SimplicialPresheaf (A × Bᵒᵖ)`. -/
def BimoduleCollageObj (A B : SmallSimplicialCategory.{u})
    (_P : SimplicialPresheaf (SimplicialCategoryProduct.obj A (NativeCoherentOpposite.O B))) :
    Type u :=
  A ⊕ B

namespace BimoduleCollage

variable {A B : SmallSimplicialCategory.{u}}
variable (P : SimplicialPresheaf (SimplicialCategoryProduct.obj A (NativeCoherentOpposite.O B)))

abbrev empty : SSet.{u} := (⊥ : (𝟙_ SSet.{u}).Subcomplex)

theorem empty_elim {d : SimplexCategoryᵒᵖ} (x : empty.{u}.obj d) : False := x.property

def hom (x y : BimoduleCollageObj A B P) : SSet.{u} :=
  match x, y with
  | .inl a₁, .inl a₂ => a₁ ⟶[SSet.{u}] a₂
  | .inr b₁, .inr b₂ => b₁ ⟶[SSet.{u}] b₂
  | .inl a, .inr b => P.value (a, op b)
  | .inr _, .inl _ => empty.{u}

/-- Left action of `A` on `P(a, b)`: `(a₁ ⟶ a₂) ⊗ P(a₂, b) ⟶ P(a₁, b)`. -/
def leftAct (a₁ a₂ : A) (b : B) :
    (a₁ ⟶[SSet.{u}] a₂) ⊗ P.value (a₂, op b) ⟶ P.value (a₁, op b) :=
  (lift (𝟙 (a₁ ⟶[SSet.{u}] a₂)) (toUnit _ ≫ eId SSet.{u} b) ▷ P.value (a₂, op b)) ≫
    P.action (a₁, op b) (a₂, op b)

/-- Right action of `B` on `P(a, b)`: `P(a, b₁) ⊗ (b₁ ⟶ b₂) ⟶ P(a, b₂)`. -/
def rightAct (a : A) (b₁ b₂ : B) :
    P.value (a, op b₁) ⊗ (b₁ ⟶[SSet.{u}] b₂) ⟶ P.value (a, op b₂) :=
  (β_ _ _).hom ≫
    (lift (toUnit _ ≫ eId SSet.{u} a) (𝟙 (b₁ ⟶[SSet.{u}] b₂)) ▷ P.value (a, op b₁)) ≫
    P.action (a, op b₂) (a, op b₁)

def comp (x y z : BimoduleCollageObj A B P) : (hom P x y ⊗ hom P y z) ⟶ hom P x z :=
  match x, y, z with
  | .inl a₁, .inl a₂, .inl a₃ => eComp SSet.{u} a₁ a₂ a₃
  | .inr b₁, .inr b₂, .inr b₃ => eComp SSet.{u} b₁ b₂ b₃
  | .inl a₁, .inl a₂, .inr b => leftAct P a₁ a₂ b
  | .inl a, .inr b₁, .inr b₂ => rightAct P a b₁ b₂
  | .inr _, .inl _, _ => fst _ _ ≫ Subcomplex.isInitialBot.to _
  | .inl _, .inr _, .inl _ => snd _ _ ≫ Subcomplex.isInitialBot.to _
  | .inr _, .inr _, .inl _ => snd _ _ ≫ Subcomplex.isInitialBot.to _

set_option backward.isDefEq.respectTransparency false in
theorem action_app_comp {C : SmallSimplicialCategory.{u}} (Q : SimplicialPresheaf C)
    {x y z : C} {d : SimplexCategoryᵒᵖ}
    (f : (x ⟶[SSet.{u}] y).obj d) (g : (y ⟶[SSet.{u}] z).obj d) (v : (Q.value z).obj d) :
    (Q.action x z).app d ((eComp SSet.{u} x y z).app d (f, g), v) =
      (Q.action x y).app d (f, (Q.action y z).app d (g, v)) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Q.action_comp x y z) d) ⟨f, g, v⟩

set_option backward.isDefEq.respectTransparency false in
theorem action_app_id {C : SmallSimplicialCategory.{u}} (Q : SimplicialPresheaf C)
    {x : C} {d : SimplexCategoryᵒᵖ} (v : (Q.value x).obj d) :
    (Q.action x x).app d ((eId SSet.{u} x).app d PUnit.unit, v) = v :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Q.action_id x) d) v

theorem eId_comp_app {C : SmallSimplicialCategory.{u}} {x y : C} {d : SimplexCategoryᵒᵖ}
    (f : (x ⟶[SSet.{u}] y).obj d) :
    (eComp SSet.{u} x x y).app d ((eId SSet.{u} x).app d PUnit.unit, f) = f :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{u} x y) d) f

theorem comp_eId_app {C : SmallSimplicialCategory.{u}} {x y : C} {d : SimplexCategoryᵒᵖ}
    (f : (x ⟶[SSet.{u}] y).obj d) :
    (eComp SSet.{u} x y y).app d (f, (eId SSet.{u} y).app d PUnit.unit) = f :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{u} x y) d) f

set_option backward.isDefEq.respectTransparency false in
instance enrichedCategory : EnrichedCategory SSet.{u} (BimoduleCollageObj A B P) where
  Hom := hom P
  id
    | .inl a => eId SSet.{u} a
    | .inr b => eId SSet.{u} b
  comp := comp P
  id_comp
    | .inl a₁, .inl a₂ => e_id_comp SSet.{u} a₁ a₂
    | .inr b₁, .inr b₂ => e_id_comp SSet.{u} b₁ b₂
    | .inr _, .inl _ => Subcomplex.isInitialBot.hom_ext _ _
    | .inl a, .inr b => by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro v
        exact action_app_id P (x := (a, op b)) v
  comp_id
    | .inl a₁, .inl a₂ => e_comp_id SSet.{u} a₁ a₂
    | .inr b₁, .inr b₂ => e_comp_id SSet.{u} b₁ b₂
    | .inr _, .inl _ => Subcomplex.isInitialBot.hom_ext _ _
    | .inl a, .inr b => by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro v
        exact action_app_id P (x := (a, op b)) v
  assoc := by
    rintro (a₁ | b₁) (a₂ | b₂) (a₃ | b₃) (a₄ | b₄)
    · exact e_assoc SSet.{u} a₁ a₂ a₃ a₄
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨f, g, v⟩
      have h1 := action_app_comp P (x := (a₁, op b₄)) (y := (a₂, op b₄)) (z := (a₃, op b₄))
        (f, (eId SSet.{u} b₄).app d PUnit.unit) (g, (eId SSet.{u} b₄).app d PUnit.unit) v
      have hid := eId_comp_app ((eId SSet.{u} b₄).app d PUnit.unit)
      change (P.action (a₁, op b₄) (a₃, op b₄)).app d
          (((eComp SSet.{u} a₁ a₂ a₃).app d (f, g), (eId SSet.{u} b₄).app d PUnit.unit), v) =
        (P.action (a₁, op b₄) (a₂, op b₄)).app d
          ((f, (eId SSet.{u} b₄).app d PUnit.unit),
            (P.action (a₂, op b₄) (a₃, op b₄)).app d ((g, (eId SSet.{u} b₄).app d PUnit.unit), v))
      rw [← h1]
      congr 2
      exact Prod.ext rfl hid.symm
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, _, h⟩
      exact (empty_elim h).elim
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨f, v, g⟩
      have hL := action_app_comp P (x := (a₁, op b₄)) (y := (a₁, op b₃)) (z := (a₂, op b₃))
        ((eId SSet.{u} a₁).app d PUnit.unit, g) (f, (eId SSet.{u} b₃).app d PUnit.unit) v
      have hR := action_app_comp P (x := (a₁, op b₄)) (y := (a₂, op b₄)) (z := (a₂, op b₃))
        (f, (eId SSet.{u} b₄).app d PUnit.unit) ((eId SSet.{u} a₂).app d PUnit.unit, g) v
      have ha1 := eId_comp_app (x := a₁) (y := a₂) f
      have ha2 := comp_eId_app (x := a₁) (y := a₂) f
      have hb1 := eId_comp_app (x := b₃) (y := b₄) g
      have hb2 := comp_eId_app (x := b₃) (y := b₄) g
      change (P.action (a₁, op b₄) (a₁, op b₃)).app d
          (((eId SSet.{u} a₁).app d PUnit.unit, g),
            (P.action (a₁, op b₃) (a₂, op b₃)).app d ((f, (eId SSet.{u} b₃).app d PUnit.unit), v)) =
        (P.action (a₁, op b₄) (a₂, op b₄)).app d
          ((f, (eId SSet.{u} b₄).app d PUnit.unit),
            (P.action (a₂, op b₄) (a₂, op b₃)).app d (((eId SSet.{u} a₂).app d PUnit.unit, g), v))
      rw [← hL, ← hR]
      congr 2
      exact Prod.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm)
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, h, _⟩
      exact (empty_elim h).elim
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, h, _⟩
      exact (empty_elim h).elim
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, _, h⟩
      exact (empty_elim h).elim
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨v, f, g⟩
      have h1 := action_app_comp P (x := (a₁, op b₄)) (y := (a₁, op b₃)) (z := (a₁, op b₂))
        ((eId SSet.{u} a₁).app d PUnit.unit, g) ((eId SSet.{u} a₁).app d PUnit.unit, f) v
      have hid := eId_comp_app ((eId SSet.{u} a₁).app d PUnit.unit)
      change (P.action (a₁, op b₄) (a₁, op b₃)).app d
          (((eId SSet.{u} a₁).app d PUnit.unit, g),
            (P.action (a₁, op b₃) (a₁, op b₂)).app d (((eId SSet.{u} a₁).app d PUnit.unit, f), v)) =
        (P.action (a₁, op b₄) (a₁, op b₂)).app d
          (((eId SSet.{u} a₁).app d PUnit.unit, (eComp SSet.{u} b₂ b₃ b₄).app d (f, g)), v)
      rw [← h1]
      congr 2
      exact Prod.ext hid rfl
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨h, _, _⟩
      exact (empty_elim h).elim
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨h, _, _⟩
      exact (empty_elim h).elim
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨h, _, _⟩
      exact (empty_elim h).elim
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨h, _, _⟩
      exact (empty_elim h).elim
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, h, _⟩
      exact (empty_elim h).elim
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, h, _⟩
      exact (empty_elim h).elim
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, _, h⟩
      exact (empty_elim h).elim
    · exact e_assoc SSet.{u} b₁ b₂ b₃ b₄

/-- The simplicial bimodule collage as a `SmallSimplicialCategory.{u}`. -/
abbrev cat
    (P : SimplicialPresheaf (SimplicialCategoryProduct.obj A (NativeCoherentOpposite.O B))) :
    SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} (BimoduleCollageObj A B P)

theorem intervalHom_subsingleton (i j : intervalCat.{u}) (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((i ⟶[SSet.{u}] j).obj d) := by
  change Subsingleton ((show ULift.{u} (Fin 2) from i) ⟶ (show ULift.{u} (Fin 2) from j))
  infer_instance

/-- Projection of the bimodule collage to `[1]`. -/
def proj : cat P ⟶ intervalCat.{u} where
  obj
    | .inl _ => ULift.up (0 : Fin 2)
    | .inr _ => ULift.up (1 : Fin 2)
  map
    | .inl _, .inl _ =>
        { app := fun _ ↦ ↾fun _ ↦ (𝟙 (ULift.up (0 : Fin 2)) :
            (ULift.up (0 : Fin 2) : ULift.{u} (Fin 2)) ⟶ ULift.up 0)
          naturality := fun _ _ _ ↦ rfl }
    | .inr _, .inr _ =>
        { app := fun _ ↦ ↾fun _ ↦ (𝟙 (ULift.up (1 : Fin 2)) :
            (ULift.up (1 : Fin 2) : ULift.{u} (Fin 2)) ⟶ ULift.up 1)
          naturality := fun _ _ _ ↦ rfl }
    | .inl _, .inr _ =>
        { app := fun _ ↦ ↾fun _ ↦
            @homOfLE (ULift.{u} (Fin 2)) _ (ULift.up 0) (ULift.up 1) (by decide)
          naturality := fun _ _ _ ↦ rfl }
    | .inr _, .inl _ => Subcomplex.isInitialBot.to _
  map_id
    | .inl _ => by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _
        exact (intervalHom_subsingleton _ _ d).elim _ _
    | .inr _ => by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _
        exact (intervalHom_subsingleton _ _ d).elim _ _
  map_comp x y z := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨f, g⟩
    cases x <;> cases y <;> cases z
    all_goals try exact (empty_elim f).elim
    all_goals try exact (empty_elim g).elim
    all_goals exact (intervalHom_subsingleton _ _ d).elim _ _

/-- The collage is locally Kan whenever `A`, `B` are locally Kan and `P` is pointwise Kan. -/
theorem locallyKan
    (hA : ∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex)
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (hP : ∀ x y, (P.value (x, op y)).KanComplex) :
    ∀ x y : cat P, (x ⟶[SSet.{u}] y).KanComplex := by
  rintro (a₁ | b₁) (a₂ | b₂)
  · exact hA a₁ a₂
  · exact hP a₁ b₂
  · exact empty_kanComplex
  · exact hB b₁ b₂

/-- Inclusion of `A` into the `0`-block of the bimodule collage. -/
def inl : A ⟶ cat P where
  obj := Sum.inl
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    change eComp SSet.{u} _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} _ _ _
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]

/-- Inclusion of `B` into the `1`-block of the bimodule collage. -/
def inr : B ⟶ cat P where
  obj := Sum.inr
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    change eComp SSet.{u} _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} _ _ _
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Functoriality of `BimoduleCollage` in `(F : A ⟶ A', G : B ⟶ B', α : P ⟶ (F × Gᵒᵖ)^* P')`. -/
def map {A' B' : SmallSimplicialCategory.{u}}
    {P' : SimplicialPresheaf (SimplicialCategoryProduct.obj A' (NativeCoherentOpposite.O B'))}
    (F : A ⟶ A') (G : B ⟶ B')
    (α : SimplicialPresheafDiagram.mk P ⟶
      (SimplicialPresheafDiagram.restrict
        (SimplicialCategoryProduct.map F (NativeCoherentOpposite.opHom G))).obj ⟨P'⟩) :
    cat P ⟶ cat P' where
  obj
    | .inl a => .inl (F.obj a)
    | .inr b => .inr (G.obj b)
  map
    | .inl a₁, .inl a₂ => F.map a₁ a₂
    | .inr b₁, .inr b₂ => G.map b₁ b₂
    | .inl a, .inr b => SimplicialPresheafDiagram.component α (a, op b)
    | .inr _, .inl _ => 𝟙 _
  map_id
    | .inl a => F.map_id a
    | .inr b => G.map_id b
  map_comp x y z := by
    cases x <;> cases y <;> cases z
    · exact F.map_comp _ _ _
    · case inl.inl.inr a₁ a₂ b =>
        have hnat := SimplicialPresheaf.Transformation.action_naturality α (a₁, op b) (a₂, op b)
        rw [SimplicialPresheafDiagram.restrict_action] at hnat
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨f, v⟩
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app hnat d)
          ⟨⟨f, (eId SSet.{u} b).app d PUnit.unit⟩, v⟩
        have hGid : (G.map b b).app d ((eId SSet.{u} b).app d PUnit.unit) =
            (eId SSet.{u} (G.obj b)).app d PUnit.unit :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id b) d) PUnit.unit
        change (SimplicialPresheafDiagram.component α (a₁, op b)).app d
            ((P.action (a₁, op b) (a₂, op b)).app d ((f, (eId SSet.{u} b).app d PUnit.unit), v)) =
          (P'.action (F.obj a₁, op (G.obj b)) (F.obj a₂, op (G.obj b))).app d
            (((F.map a₁ a₂).app d f, (eId SSet.{u} (G.obj b)).app d PUnit.unit),
              (SimplicialPresheafDiagram.component α (a₂, op b)).app d v)
        rw [← hGid]
        exact h
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, h⟩
      exact (empty_elim h).elim
    · case inl.inr.inr a b₁ b₂ =>
        have hnat := SimplicialPresheaf.Transformation.action_naturality α (a, op b₂) (a, op b₁)
        rw [SimplicialPresheafDiagram.restrict_action] at hnat
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨v, g⟩
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app hnat d)
          ⟨⟨(eId SSet.{u} a).app d PUnit.unit, g⟩, v⟩
        have hFid : (F.map a a).app d ((eId SSet.{u} a).app d PUnit.unit) =
            (eId SSet.{u} (F.obj a)).app d PUnit.unit :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id a) d) PUnit.unit
        change (SimplicialPresheafDiagram.component α (a, op b₂)).app d
            ((P.action (a, op b₂) (a, op b₁)).app d (((eId SSet.{u} a).app d PUnit.unit, g), v)) =
          (P'.action (F.obj a, op (G.obj b₂)) (F.obj a, op (G.obj b₁))).app d
            (((eId SSet.{u} (F.obj a)).app d PUnit.unit, (G.map b₁ b₂).app d g),
              (SimplicialPresheafDiagram.component α (a, op b₁)).app d v)
        rw [← hFid]
        exact h
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨h, _⟩
      exact (empty_elim h).elim
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨h, _⟩
      exact (empty_elim h).elim
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, h⟩
      exact (empty_elim h).elim
    · exact G.map_comp _ _ _

theorem map_proj {A' B' : SmallSimplicialCategory.{u}}
    {P' : SimplicialPresheaf (SimplicialCategoryProduct.obj A' (NativeCoherentOpposite.O B'))}
    (F : A ⟶ A') (G : B ⟶ B')
    (α : SimplicialPresheafDiagram.mk P ⟶
      (SimplicialPresheafDiagram.restrict
        (SimplicialCategoryProduct.map F (NativeCoherentOpposite.opHom G))).obj ⟨P'⟩) :
    BimoduleCollage.map P F G α ≫ proj P' = proj P := by
  apply EnrichedFunctor.ext _ (fun x ↦ by cases x <;> rfl)
  intro x y
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro f
  cases x <;> cases y
  · exact (intervalHom_subsingleton _ _ d).elim _ _
  · exact (intervalHom_subsingleton _ _ d).elim _ _
  · exact (empty_elim f).elim
  · exact (intervalHom_subsingleton _ _ d).elim _ _

/-- `BimoduleCollage.map F G α` is a Bergner equivalence whenever `F`, `G` are Bergner
equivalences and `α` is a pointwise geometric weak equivalence. -/
theorem isGeometricEquivalence_map {A' B' : SmallSimplicialCategory.{u}}
    {P' : SimplicialPresheaf (SimplicialCategoryProduct.obj A' (NativeCoherentOpposite.O B'))}
    (F : A ⟶ A') (G : B ⟶ B')
    (α : SimplicialPresheafDiagram.mk P ⟶
      (SimplicialPresheafDiagram.restrict
        (SimplicialCategoryProduct.map F (NativeCoherentOpposite.opHom G))).obj ⟨P'⟩)
    (hF : SimplicialFunctor.IsGeometricEquivalence F)
    (hG : SimplicialFunctor.IsGeometricEquivalence G)
    (hα : ∀ a b, simplicialGeometricWeakEquivalences
      (SimplicialPresheafDiagram.component α (a, op b))) :
    SimplicialFunctor.IsGeometricEquivalence (BimoduleCollage.map P F G α) := by
  rw [← JoyalBergner.bergnerWeakEquivalences_iff] at hF hG ⊢
  refine ⟨?_, ⟨?_⟩⟩
  · rintro (a₁ | b₁) (a₂ | b₂)
    · exact hF.1 a₁ a₂
    · exact hα a₁ b₂
    · exact simplicialGeometricWeakEquivalences.id_mem _
    · exact hG.1 b₁ b₂
  · rintro (a' | b')
    · obtain ⟨a, ⟨iso⟩⟩ := hF.2.mem_essImage (SimplicialComponents.of a')
      refine ⟨SimplicialComponents.of (.inl a), ⟨?_⟩⟩
      exact (SimplicialComponents.componentFunctor (inl P')).mapIso iso
    · obtain ⟨b, ⟨iso⟩⟩ := hG.2.mem_essImage (SimplicialComponents.of b')
      refine ⟨SimplicialComponents.of (.inr b), ⟨?_⟩⟩
      exact (SimplicialComponents.componentFunctor (inr P')).mapIso iso

/-- The nerve projection of a bimodule collage into `Δ[1]`. -/
abbrev nerveProj : simplicialNerveFunctor.obj (cat P) ⟶ (Δ[1] : SSet.{u}) :=
  simplicialNerveFunctor.map (proj P) ≫ intervalNerveIso.hom

theorem intervalNerveIso_hom_obj {d : SimplexCategoryᵒᵖ}
    (σ : (simplicialNerveFunctor.obj intervalCat.{u}).obj d)
    (i : Fin (d.unop.len + 1)) :
    ((SSet.stdSimplex.isoNerve.{u} 1).hom.app d (intervalNerveIso.hom.app d σ)).obj i =
      σ.obj ⟨⟨i⟩⟩ := by
  have hcomp : intervalNerveIso.hom ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom =
      (discreteSimplicialNerveIso (ULift.{u} (Fin 2))).inv := by
    simp only [intervalNerveIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hc : (SSet.stdSimplex.isoNerve.{u} 1).hom.app d (intervalNerveIso.hom.app d σ) =
      (discreteSimplicialNerveIso (ULift.{u} (Fin 2))).inv.app d σ :=
    sset_comp_app_eq hcomp σ
  have hinv : (discreteSimplicialNerveIso (ULift.{u} (Fin 2))).hom.app d
      ((discreteSimplicialNerveIso (ULift.{u} (Fin 2))).inv.app d σ) = σ :=
    sset_comp_app_eq (discreteSimplicialNerveIso (ULift.{u} (Fin 2))).inv_hom_id σ
  rw [← hc, discreteSimplicialNerveIso_hom] at hinv
  exact congrArg (fun F : cosimplicialThickening.obj d.unop ⟶ intervalCat.{u} ↦ F.obj ⟨⟨i⟩⟩) hinv

theorem intervalNerveIso_hom_const {d : SimplexCategoryᵒᵖ} (k : Fin 2)
    (σ : (simplicialNerveFunctor.obj intervalCat.{u}).obj d)
    (x : (Δ[0] : SSet.{u}).obj d)
    (h : ∀ i : cosimplicialThickening.obj d.unop, σ.obj i = ULift.up k) :
    intervalNerveIso.hom.app d σ =
      (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app d x := by
  have hinj : Function.Injective ((SSet.stdSimplex.isoNerve.{u} 1).hom.app d) :=
    (isIso_iff_bijective _).1 inferInstance |>.1
  apply hinj
  apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  rw [intervalNerveIso_hom_obj]
  have hi := h ⟨⟨i⟩⟩
  rw [hi]
  change ULift.up k = (((SSet.const (stdSimplex.obj₀Equiv.symm k) ≫
    (SSet.stdSimplex.isoNerve.{u} 1).hom).app d x).obj i)
  rw [SSet.const_comp]
  rfl

theorem inl_nerveProj :
    simplicialNerveFunctor.map (inl P) ≫ nerveProj P =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ
  exact intervalNerveIso_hom_const 0 (σ ≫ inl P ≫ proj P)
    ((stdSimplex.isTerminalObj₀.from _).app d σ) (fun _ ↦ rfl)

theorem inr_nerveProj :
    simplicialNerveFunctor.map (inr P) ≫ nerveProj P =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ
  exact intervalNerveIso_hom_const 1 (σ ≫ inr P ≫ proj P)
    ((stdSimplex.isTerminalObj₀.from _).app d σ) (fun _ ↦ rfl)

theorem nerveProj_app_eq_const_iff {d : SimplexCategoryᵒᵖ}
    (σ : (simplicialNerveFunctor.obj (cat P)).obj d) (k : Fin 2)
    (x : (Δ[0] : SSet.{u}).obj d) :
    (nerveProj P).app d σ =
      (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app d x ↔
      ∀ i : cosimplicialThickening.obj d.unop, ((proj P).obj (σ.obj i)).down = k := by
  constructor
  · intro h i
    have h1 := congrArg (fun t ↦
      ((SSet.stdSimplex.isoNerve.{u} 1).hom.app d t).obj i.as.down) h
    have hL : ((SSet.stdSimplex.isoNerve.{u} 1).hom.app d ((nerveProj P).app d σ)).obj i.as.down =
        (proj P).obj (σ.obj i) :=
      intervalNerveIso_hom_obj (σ ≫ proj P) i.as.down
    have hR : ((SSet.stdSimplex.isoNerve.{u} 1).hom.app d
        ((SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app d x)).obj
        i.as.down = ULift.up k := by
      change (((SSet.const (stdSimplex.obj₀Equiv.symm k) ≫
        (SSet.stdSimplex.isoNerve.{u} 1).hom).app d x).obj i.as.down) = _
      rw [SSet.const_comp]
      rfl
    exact congrArg ULift.down (hL.symm.trans (h1.trans hR))
  · intro h
    exact intervalNerveIso_hom_const k (σ ≫ proj P) x (fun i ↦ ULift.ext (h i))

theorem transport_id_eq {C : SmallSimplicialCategory.{u}} {x y : C} (h : x = y) :
    eId SSet.{u} x ≫ eqToHom (congrArg (fun t : C ↦ (t ⟶[SSet.{u}] t)) h) =
      eId SSet.{u} y := by
  subst y; simp

theorem transport_comp_eq {C : SmallSimplicialCategory.{u}} {x y z x' y' z' : C}
    (hx : x = x') (hy : y = y') (hz : z = z') :
    eComp SSet.{u} x y z ≫ eqToHom (by rw [hx, hz]) =
      (eqToHom (by rw [hx, hy]) ⊗ₘ eqToHom (by rw [hy, hz])) ≫
        eComp SSet.{u} x' y' z' := by
  subst x'; subst y'; subst z'
  simp only [eqToHom_refl, tensorHom_id, id_whiskerRight, Category.comp_id, Category.id_comp]

theorem cancel_eqToHom_eq {X Y Z : SSet.{u}} (g : X ⟶ Y) (e₁ : Y = Z) (e₂ : Z = Y) :
    (g ≫ eqToHom e₁) ≫ eqToHom e₂ = g := by
  subst Z; simp

/-- The strict `0`-fiber of `N(BimoduleCollage P) ⟶ Δ[1]` is canonically `N(A)`. -/
def fiberZeroIso :
    simplicialNerveFunctor.obj A ≅ correspondenceFiber (nerveProj P) 0 := by
  let fst₀ : correspondenceFiber (nerveProj P) 0 ⟶ simplicialNerveFunctor.obj (cat P) :=
    pullback.fst (nerveProj P) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  let snd₀ : correspondenceFiber (nerveProj P) 0 ⟶ (Δ[0] : SSet.{u}) :=
    pullback.snd (nerveProj P) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  let f : simplicialNerveFunctor.obj A ⟶ correspondenceFiber (nerveProj P) 0 :=
    pullback.lift (simplicialNerveFunctor.map (inl P)) (stdSimplex.isTerminalObj₀.from _)
      (inl_nerveProj P)
  have hf : IsIso f := by
    refine (NatTrans.isIso_iff_isIso_app f).2 fun d ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · rcases d with ⟨d⟩
      intro σ₁ σ₂ h
      have h1 : σ₁ ≫ inl P = σ₂ ≫ inl P := by
        have h' := congrArg (fun z ↦ fst₀.app (op d) z) h
        have hf1 : fst₀.app (op d) (f.app (op d) σ₁) = σ₁ ≫ inl P :=
          (sset_comp_app_eq (pullback.lift_fst _ _ _) σ₁).trans
            (simplicialNerveFunctor_map_app (inl P) σ₁)
        have hf2 : fst₀.app (op d) (f.app (op d) σ₂) = σ₂ ≫ inl P :=
          (sset_comp_app_eq (pullback.lift_fst _ _ _) σ₂).trans
            (simplicialNerveFunctor_map_app (inl P) σ₂)
        exact hf1.symm.trans (h'.trans hf2)
      have hObj : σ₁.obj = σ₂.obj :=
        funext fun x ↦ Sum.inl.inj (congrArg (fun F ↦ F.obj x) h1)
      cases σ₁ with | mk o₁ m₁ i₁ c₁ =>
      cases σ₂ with | mk o₂ m₂ i₂ c₂ =>
      dsimp only at hObj
      subst hObj
      refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
      have hm := eq_of_heq (EnrichedFunctor.mk.inj h1).2
      have hxy := congrFun (congrFun hm x) y
      change m₁ x y ≫ 𝟙 _ = m₂ x y ≫ 𝟙 _ at hxy
      rw [eqToHom_refl, Category.comp_id]
      simpa only [Category.comp_id] using hxy
    · rcases d with ⟨d⟩
      intro z
      let σ : cosimplicialThickening.obj d ⟶ cat P := fst₀.app (op d) z
      let pt : (Δ[0] : SSet.{u}).obj (op d) := snd₀.app (op d) z
      have hz : (nerveProj P).app (op d) σ =
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op d) pt :=
        pullback_app_eq z
      have h0 : ∀ x, ((proj P).obj (σ.obj x)).down = 0 := (nerveProj_app_eq_const_iff P σ 0 pt).1 hz
      have hInl : ∀ x, ∃ a : A, σ.obj x = Sum.inl a := fun x ↦ by
        rcases hσ : σ.obj x with a | b
        · exact ⟨a, rfl⟩
        · have := h0 x; rw [hσ] at this; exact absurd this (by simp [proj])
      choose aObj haObj using hInl
      let τ : cosimplicialThickening.obj d ⟶ A :=
        { obj := aObj
          map := fun x y ↦ σ.map x y ≫
            eqToHom (congrArg₂ (fun u v : cat P ↦ (u ⟶[SSet.{u}] v)) (haObj x) (haObj y))
          map_id := fun x ↦ by
            rw [← Category.assoc, σ.map_id]
            exact transport_id_eq (C := cat P) (haObj x)
          map_comp := fun x y z' ↦ by
            rw [← Category.assoc, σ.map_comp, Category.assoc]
            rw [transport_comp_eq (C := cat P) (haObj x) (haObj y) (haObj z'),
              ← tensorHom_comp_tensorHom_assoc]
            rfl }
      refine ⟨τ, ?_⟩
      apply SSet.yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        change (f ≫ fst₀).app (op d) τ = σ
        rw [pullback.lift_fst]
        refine EnrichedFunctor.ext _ (fun x ↦ (haObj x).symm) (fun x y ↦ ?_)
        change ((σ.map x y ≫ eqToHom _) ≫ 𝟙 _) ≫ eqToHom _ = σ.map x y
        rw [Category.comp_id]
        exact cancel_eqToHom_eq _ _ _
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact asIso f

@[reassoc (attr := simp)]
theorem fiberZeroIso_hom_fst :
    (fiberZeroIso P).hom ≫ pullback.fst _ _ = simplicialNerveFunctor.map (inl P) :=
  pullback.lift_fst _ _ _

/-- The strict `1`-fiber of `N(BimoduleCollage P) ⟶ Δ[1]` is canonically `N(B)`. -/
def fiberOneIso :
    simplicialNerveFunctor.obj B ≅ correspondenceFiber (nerveProj P) 1 := by
  let fst₁ : correspondenceFiber (nerveProj P) 1 ⟶ simplicialNerveFunctor.obj (cat P) :=
    pullback.fst (nerveProj P) (SSet.const (stdSimplex.obj₀Equiv.symm 1))
  let snd₁ : correspondenceFiber (nerveProj P) 1 ⟶ (Δ[0] : SSet.{u}) :=
    pullback.snd (nerveProj P) (SSet.const (stdSimplex.obj₀Equiv.symm 1))
  let f : simplicialNerveFunctor.obj B ⟶ correspondenceFiber (nerveProj P) 1 :=
    pullback.lift (simplicialNerveFunctor.map (inr P)) (stdSimplex.isTerminalObj₀.from _)
      (inr_nerveProj P)
  have hf : IsIso f := by
    refine (NatTrans.isIso_iff_isIso_app f).2 fun d ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · rcases d with ⟨d⟩
      intro σ₁ σ₂ h
      have h1 : σ₁ ≫ inr P = σ₂ ≫ inr P := by
        have h' := congrArg (fun z ↦ fst₁.app (op d) z) h
        have hf1 : fst₁.app (op d) (f.app (op d) σ₁) = σ₁ ≫ inr P :=
          (sset_comp_app_eq (pullback.lift_fst _ _ _) σ₁).trans
            (simplicialNerveFunctor_map_app (inr P) σ₁)
        have hf2 : fst₁.app (op d) (f.app (op d) σ₂) = σ₂ ≫ inr P :=
          (sset_comp_app_eq (pullback.lift_fst _ _ _) σ₂).trans
            (simplicialNerveFunctor_map_app (inr P) σ₂)
        exact hf1.symm.trans (h'.trans hf2)
      have hObj : σ₁.obj = σ₂.obj :=
        funext fun x ↦ Sum.inr.inj (congrArg (fun F ↦ F.obj x) h1)
      cases σ₁ with | mk o₁ m₁ i₁ c₁ =>
      cases σ₂ with | mk o₂ m₂ i₂ c₂ =>
      dsimp only at hObj
      subst hObj
      refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
      have hm := eq_of_heq (EnrichedFunctor.mk.inj h1).2
      have hxy := congrFun (congrFun hm x) y
      change m₁ x y ≫ 𝟙 _ = m₂ x y ≫ 𝟙 _ at hxy
      rw [eqToHom_refl, Category.comp_id]
      simpa only [Category.comp_id] using hxy
    · rcases d with ⟨d⟩
      intro z
      let σ : cosimplicialThickening.obj d ⟶ cat P := fst₁.app (op d) z
      let pt : (Δ[0] : SSet.{u}).obj (op d) := snd₁.app (op d) z
      have hz : (nerveProj P).app (op d) σ =
          (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op d) pt :=
        pullback_app_eq z
      have h1 : ∀ x, ((proj P).obj (σ.obj x)).down = 1 := (nerveProj_app_eq_const_iff P σ 1 pt).1 hz
      have hInr : ∀ x, ∃ b : B, σ.obj x = Sum.inr b := fun x ↦ by
        rcases hσ : σ.obj x with a | b
        · have := h1 x; rw [hσ] at this; exact absurd this (by simp [proj])
        · exact ⟨b, rfl⟩
      choose bObj hbObj using hInr
      let τ : cosimplicialThickening.obj d ⟶ B :=
        { obj := bObj
          map := fun x y ↦ σ.map x y ≫
            eqToHom (congrArg₂ (fun u v : cat P ↦ (u ⟶[SSet.{u}] v)) (hbObj x) (hbObj y))
          map_id := fun x ↦ by
            rw [← Category.assoc, σ.map_id]
            exact transport_id_eq (C := cat P) (hbObj x)
          map_comp := fun x y z' ↦ by
            rw [← Category.assoc, σ.map_comp, Category.assoc]
            rw [transport_comp_eq (C := cat P) (hbObj x) (hbObj y) (hbObj z'),
              ← tensorHom_comp_tensorHom_assoc]
            rfl }
      refine ⟨τ, ?_⟩
      apply SSet.yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        change (f ≫ fst₁).app (op d) τ = σ
        rw [pullback.lift_fst]
        refine EnrichedFunctor.ext _ (fun x ↦ (hbObj x).symm) (fun x y ↦ ?_)
        change ((σ.map x y ≫ eqToHom _) ≫ 𝟙 _) ≫ eqToHom _ = σ.map x y
        rw [Category.comp_id]
        exact cancel_eqToHom_eq _ _ _
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact asIso f

@[reassoc (attr := simp)]
theorem fiberOneIso_hom_fst :
    (fiberOneIso P).hom ≫ pullback.fst _ _ = simplicialNerveFunctor.map (inr P) :=
  pullback.lift_fst _ _ _

end BimoduleCollage

/-! ### Splitting a small simplicial category over `[1]` -/

section SimplicialOverInterval

set_option backward.isDefEq.respectTransparency false

variable {E : SmallSimplicialCategory.{u}} (q : E ⟶ intervalCat.{u})

/-- The full simplicial subcategory of `E` on objects lying over `k : Fin 2`. -/
abbrev FiberCatObj {E : SmallSimplicialCategory.{u}}
    (q : E ⟶ intervalCat.{u}) (k : Fin 2) : Type u :=
  { x : E // (q.obj x).down = k }

@[instance_reducible]
def fiberCatEnrichment (k : Fin 2) :
    EnrichedCategory SSet.{u} (FiberCatObj q k) where
  Hom x y := x.1 ⟶[SSet.{u}] y.1
  id x := eId SSet.{u} x.1
  comp x y z := eComp SSet.{u} x.1 y.1 z.1
  id_comp x y := e_id_comp SSet.{u} x.1 y.1
  comp_id x y := e_comp_id SSet.{u} x.1 y.1
  assoc w x y z := e_assoc SSet.{u} w.1 x.1 y.1 z.1

abbrev fiberCat (q : E ⟶ intervalCat.{u}) (k : Fin 2) : SmallSimplicialCategory.{u} :=
  @EnrichedCat.of SSet.{u} _ _ (FiberCatObj q k) (fiberCatEnrichment q k)

def fiberIncl (k : Fin 2) : fiberCat q k ⟶ E where
  obj := Subtype.val
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    change eComp SSet.{u} _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} _ _ _
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]

/-- Backward homs in a simplicial category over `[1]` are empty. -/
theorem backwardHom_empty {x y : E} (hx : (q.obj x).down = 1) (hy : (q.obj y).down = 0)
    {d : SimplexCategoryᵒᵖ} (f : (x ⟶[SSet.{u}] y).obj d) : False := by
  have hle : (show ULift.{u} (Fin 2) from q.obj x) ≤ q.obj y :=
    leOfHom (show (show ULift.{u} (Fin 2) from q.obj x) ⟶ q.obj y from (q.map x y).app d f)
  change (q.obj x).down ≤ (q.obj y).down at hle
  rw [hx, hy] at hle
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

def backwardHomIsoEmpty {x y : E} (hx : (q.obj x).down = 1) (hy : (q.obj y).down = 0) :
    (x ⟶[SSet.{u}] y) ≅ BimoduleCollage.empty.{u} where
  hom :=
    { app := fun _ ↦ ↾fun f ↦ (backwardHom_empty q hx hy f).elim
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro f; exact (backwardHom_empty q hx hy f).elim }
  inv := Subcomplex.isInitialBot.to _
  hom_inv_id := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro f
    exact (backwardHom_empty q hx hy f).elim
  inv_hom_id := Subcomplex.isInitialBot.hom_ext _ _

/-- The mixed-Hom simplicial presheaf on `E₀ × E₁ᵒᵖ` extracted from `q : E ⟶ [1]`. -/
def mixedHomPresheaf :
    SimplicialPresheaf
      (SimplicialCategoryProduct.obj (fiberCat q 0) (NativeCoherentOpposite.O (fiberCat q 1))) :=
  SimplicialPresheaf.ofAction
    (fun xy ↦ (xy.1.val ⟶[SSet.{u}] xy.2.unop.val))
    (fun xy₁ xy₂ ↦
      { app := fun d ↦ ↾fun ⟨⟨f, g⟩, h⟩ ↦
          (eComp SSet.{u} xy₁.1.val xy₂.1.val xy₁.2.unop.val).app d
            (f, (eComp SSet.{u} xy₂.1.val xy₂.2.unop.val xy₁.2.unop.val).app d (h, g))
        naturality := fun d₁ d₂ θ ↦ by
          apply ConcreteCategory.hom_ext; rintro ⟨⟨f, g⟩, h⟩
          have h1 := sset_naturality_apply
            (eComp SSet.{u} xy₁.1.val xy₂.1.val xy₁.2.unop.val) θ
            (f, (eComp SSet.{u} xy₂.1.val xy₂.2.unop.val xy₁.2.unop.val).app d₁ (h, g))
          have h2 := sset_naturality_apply
            (eComp SSet.{u} xy₂.1.val xy₂.2.unop.val xy₁.2.unop.val) θ (h, g)
          exact (congrArg (fun t ↦ (eComp SSet.{u} xy₁.1.val xy₂.1.val xy₁.2.unop.val).app d₂
            ((xy₁.1.val ⟶[SSet.{u}] xy₂.1.val).map θ f, t)) h2).trans h1 })
    (fun xy ↦ by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro h
      change (eComp SSet.{u} xy.1.val xy.1.val xy.2.unop.val).app d
        ((eId SSet.{u} xy.1.val).app d PUnit.unit,
          (eComp SSet.{u} xy.1.val xy.2.unop.val xy.2.unop.val).app d
            (h, (eId SSet.{u} xy.2.unop.val).app d PUnit.unit)) = h
      rw [BimoduleCollage.comp_eId_app, BimoduleCollage.eId_comp_app])
    (fun x y z ↦ by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨⟨f₁, g₁⟩, ⟨f₂, g₂⟩, h⟩
      change (eComp SSet.{u} x.1.val z.1.val x.2.unop.val).app d
          ((eComp SSet.{u} x.1.val y.1.val z.1.val).app d (f₁, f₂),
            (eComp SSet.{u} z.1.val z.2.unop.val x.2.unop.val).app d
              (h, (eComp SSet.{u} z.2.unop.val y.2.unop.val x.2.unop.val).app d (g₂, g₁))) =
        (eComp SSet.{u} x.1.val y.1.val x.2.unop.val).app d
          (f₁, (eComp SSet.{u} y.1.val y.2.unop.val x.2.unop.val).app d
            ((eComp SSet.{u} y.1.val z.1.val y.2.unop.val).app d
              (f₂, (eComp SSet.{u} z.1.val z.2.unop.val y.2.unop.val).app d (h, g₂)), g₁))
      have ha (w a b c : E) (u : (w ⟶[SSet.{u}] a).obj d) (v : (a ⟶[SSet.{u}] b).obj d)
          (t : (b ⟶[SSet.{u}] c).obj d) :
          (eComp SSet.{u} w b c).app d ((eComp SSet.{u} w a b).app d (u, v), t) =
            (eComp SSet.{u} w a c).app d (u, (eComp SSet.{u} a b c).app d (v, t)) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (e_assoc SSet.{u} w a b c) d) ⟨u, v, t⟩
      rw [ha x.1.val y.1.val z.1.val x.2.unop.val f₁ f₂,
        ← ha z.1.val z.2.unop.val y.2.unop.val x.2.unop.val h g₂ g₁,
        ← ha y.1.val z.1.val y.2.unop.val x.2.unop.val f₂ _ g₁])

theorem mixedHomPresheaf_action_app {xy₁ xy₂ : SimplicialCategoryProduct.obj
    (fiberCat q 0) (NativeCoherentOpposite.O (fiberCat q 1))}
    {d : SimplexCategoryᵒᵖ} (f : (xy₁.1.val ⟶[SSet.{u}] xy₂.1.val).obj d)
    (g : (xy₂.2.unop.val ⟶[SSet.{u}] xy₁.2.unop.val).obj d)
    (h : (xy₂.1.val ⟶[SSet.{u}] xy₂.2.unop.val).obj d) :
    ((mixedHomPresheaf q).action xy₁ xy₂).app d ((f, g), h) =
      (eComp SSet.{u} xy₁.1.val xy₂.1.val xy₁.2.unop.val).app d
        (f, (eComp SSet.{u} xy₂.1.val xy₂.2.unop.val xy₁.2.unop.val).app d (h, g)) := by
  dsimp only [mixedHomPresheaf]
  rw [SimplicialPresheaf.ofAction_action]
  rfl

/-- Every small simplicial category over `[1]` is canonically isomorphic to the bimodule collage
of its two fibers and mixed-Hom presheaf. -/
def splitIsoFrom : BimoduleCollage.cat (mixedHomPresheaf q) ⟶ E where
  obj z := match z with
    | .inl x => x.val
    | .inr y => y.val
  map x y := match x, y with
    | .inl _, .inl _ => 𝟙 _
    | .inr _, .inr _ => 𝟙 _
    | .inl _, .inr _ => 𝟙 _
    | .inr _, .inl _ => Subcomplex.isInitialBot.to _
  map_id x := by cases x <;> exact Category.comp_id _
  map_comp x y z := by
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;> dsimp only
    · change eComp SSet.{u} _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} _ _ _
      rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    · rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨f, h⟩
      change ((mixedHomPresheaf q).action (x, op z) (y, op z)).app d
        ((f, (eId SSet.{u} z.val).app d PUnit.unit), h) = _
      rw [mixedHomPresheaf_action_app, BimoduleCollage.comp_eId_app]; rfl
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, g⟩
      exact (BimoduleCollage.empty_elim g).elim
    · rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨h, g⟩
      change ((mixedHomPresheaf q).action (x, op z) (x, op y)).app d
        (((eId SSet.{u} x.val).app d PUnit.unit, g), h) = _
      rw [mixedHomPresheaf_action_app, BimoduleCollage.eId_comp_app]; rfl
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨f, _⟩
      exact (BimoduleCollage.empty_elim f).elim
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨f, _⟩
      exact (BimoduleCollage.empty_elim f).elim
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, g⟩
      exact (BimoduleCollage.empty_elim g).elim
    · change eComp SSet.{u} _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} _ _ _
      rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]

def splitIsoToObj (x : E) :
    BimoduleCollage.cat (mixedHomPresheaf q) :=
  if h : (q.obj x).down = 0 then .inl ⟨x, h⟩ else .inr ⟨x, by have := (q.obj x).down.isLt; omega⟩

def splitIsoToMap (x y : E) :
    (x ⟶[SSet.{u}] y) ⟶ (splitIsoToObj q x ⟶[SSet.{u}] splitIsoToObj q y) :=
  if hx : (q.obj x).down = 0 then
    if hy : (q.obj y).down = 0 then
      eqToHom (by dsimp only [splitIsoToObj]; rw [dite_eq_left hx, dite_eq_left hy]; rfl)
    else
      eqToHom (by dsimp only [splitIsoToObj]; rw [dite_eq_left hx, dite_eq_right hy]; rfl)
  else
    if hy : (q.obj y).down = 0 then
      (backwardHomIsoEmpty q (by have := (q.obj x).down.isLt; omega) hy).hom ≫
        eqToHom (by dsimp only [splitIsoToObj]; rw [dite_eq_right hx, dite_eq_left hy]; rfl)
    else
      eqToHom (by dsimp only [splitIsoToObj]; rw [dite_eq_right hx, dite_eq_right hy]; rfl)

theorem splitIsoFrom_map_inl_inl {x y : E} (hx : (q.obj x).down = 0)
    (hy : (q.obj y).down = 0) {u v : BimoduleCollage.cat (mixedHomPresheaf q)}
    (hu : u = .inl ⟨x, hx⟩) (hv : v = .inl ⟨y, hy⟩)
    {e₁ : (x ⟶[SSet.{u}] y) = (u ⟶[SSet.{u}] v)}
    {e₂ : ((splitIsoFrom q).obj u ⟶[SSet.{u}] (splitIsoFrom q).obj v) = (x ⟶[SSet.{u}] y)} :
    eqToHom e₁ ≫ (splitIsoFrom q).map u v ≫ eqToHom e₂ = 𝟙 (x ⟶[SSet.{u}] y) := by
  subst hu; subst hv; simp only [splitIsoFrom, eqToHom_refl, Category.comp_id]

theorem splitIsoFrom_map_inl_inr {x y : E} (hx : (q.obj x).down = 0)
    (hy : (q.obj y).down = 1) {u v : BimoduleCollage.cat (mixedHomPresheaf q)}
    (hu : u = .inl ⟨x, hx⟩) (hv : v = .inr ⟨y, hy⟩)
    {e₁ : (x ⟶[SSet.{u}] y) = (u ⟶[SSet.{u}] v)}
    {e₂ : ((splitIsoFrom q).obj u ⟶[SSet.{u}] (splitIsoFrom q).obj v) = (x ⟶[SSet.{u}] y)} :
    eqToHom e₁ ≫ (splitIsoFrom q).map u v ≫ eqToHom e₂ = 𝟙 (x ⟶[SSet.{u}] y) := by
  subst hu; subst hv; simp only [splitIsoFrom, eqToHom_refl, Category.comp_id]

theorem splitIsoFrom_map_inr_inr {x y : E} (hx : (q.obj x).down = 1)
    (hy : (q.obj y).down = 1) {u v : BimoduleCollage.cat (mixedHomPresheaf q)}
    (hu : u = .inr ⟨x, hx⟩) (hv : v = .inr ⟨y, hy⟩)
    {e₁ : (x ⟶[SSet.{u}] y) = (u ⟶[SSet.{u}] v)}
    {e₂ : ((splitIsoFrom q).obj u ⟶[SSet.{u}] (splitIsoFrom q).obj v) = (x ⟶[SSet.{u}] y)} :
    eqToHom e₁ ≫ (splitIsoFrom q).map u v ≫ eqToHom e₂ = 𝟙 (x ⟶[SSet.{u}] y) := by
  subst hu; subst hv; simp only [splitIsoFrom, eqToHom_refl, Category.comp_id]

theorem splitIsoTo_comp_helper {u v w : BimoduleCollage.cat (mixedHomPresheaf q)}
    {u' v' w' : BimoduleCollage.cat (mixedHomPresheaf q)}
    (hu : u = u') (hv : v = v') (hw : w = w')
    {X Y Z : SSet.{u}} (hX : X = (u' ⟶[SSet.{u}] v')) (hY : Y = (v' ⟶[SSet.{u}] w'))
    (hZ : Z = (u' ⟶[SSet.{u}] w'))
    (c : X ⊗ Y ⟶ Z)
    (hc : c ≫ eqToHom hZ = (eqToHom hX ⊗ₘ eqToHom hY) ≫ eComp SSet.{u} u' v' w')
    (eZ : Z = (u ⟶[SSet.{u}] w)) (eX : X = (u ⟶[SSet.{u}] v)) (eY : Y = (v ⟶[SSet.{u}] w)) :
    c ≫ eqToHom eZ = (eqToHom eX ⊗ₘ eqToHom eY) ≫ eComp SSet.{u} u v w := by
  subst hu; subst hv; subst hw; exact hc

def splitIsoTo : E ⟶ BimoduleCollage.cat (mixedHomPresheaf q) where
  obj := splitIsoToObj q
  map := splitIsoToMap q
  map_id x := by
    dsimp only [splitIsoToMap]
    by_cases hx : (q.obj x).down = 0
    · simp only [dite_eq_left hx]
      have hobj : splitIsoToObj q x = .inl ⟨x, hx⟩ := dite_eq_left hx
      exact BimoduleCollage.transport_id_eq (C := BimoduleCollage.cat (mixedHomPresheaf q)) hobj.symm
    · simp only [dite_eq_right hx]
      have hobj : splitIsoToObj q x = .inr ⟨x, by have := (q.obj x).down.isLt; omega⟩ := dite_eq_right hx
      exact BimoduleCollage.transport_id_eq (C := BimoduleCollage.cat (mixedHomPresheaf q)) hobj.symm
  map_comp x y z := by
    dsimp only [splitIsoToMap]
    by_cases hx : (q.obj x).down = 0 <;> by_cases hy : (q.obj y).down = 0 <;> by_cases hz : (q.obj z).down = 0
    · simp only [dite_eq_left hx, dite_eq_left hy, dite_eq_left hz]
      exact splitIsoTo_comp_helper q
        (show splitIsoToObj q x = .inl ⟨x, hx⟩ from dite_eq_left hx)
        (show splitIsoToObj q y = .inl ⟨y, hy⟩ from dite_eq_left hy)
        (show splitIsoToObj q z = .inl ⟨z, hz⟩ from dite_eq_left hz)
        rfl rfl rfl (eComp SSet.{u} x y z)
        (by simp only [eqToHom_refl, tensorHom_id, id_whiskerRight, Category.comp_id, Category.id_comp]; rfl) _ _ _
    · simp only [dite_eq_left hx, dite_eq_left hy, dite_eq_right hz]
      have hz1 : (q.obj z).down = 1 := by have := (q.obj z).down.isLt; omega
      exact splitIsoTo_comp_helper q
        (show splitIsoToObj q x = .inl ⟨x, hx⟩ from dite_eq_left hx)
        (show splitIsoToObj q y = .inl ⟨y, hy⟩ from dite_eq_left hy)
        (show splitIsoToObj q z = .inr ⟨z, hz1⟩ from dite_eq_right hz)
        rfl rfl rfl (eComp SSet.{u} x y z) (by
          simp only [eqToHom_refl, tensorHom_id, id_whiskerRight, Category.comp_id, Category.id_comp]
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨f, h⟩
          change (eComp SSet.{u} x y z).app d (f, h) =
            ((mixedHomPresheaf q).action (⟨x, hx⟩, op ⟨z, hz1⟩) (⟨y, hy⟩, op ⟨z, hz1⟩)).app d
              ((f, (eId SSet.{u} z).app d PUnit.unit), h)
          rw [mixedHomPresheaf_action_app, BimoduleCollage.comp_eId_app]) _ _ _
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, g⟩
      exact (backwardHom_empty q (by have := (q.obj y).down.isLt; omega) hz g).elim
    · simp only [dite_eq_left hx, dite_eq_right hy, dite_eq_right hz]
      have hy1 : (q.obj y).down = 1 := by have := (q.obj y).down.isLt; omega
      have hz1 : (q.obj z).down = 1 := by have := (q.obj z).down.isLt; omega
      exact splitIsoTo_comp_helper q
        (show splitIsoToObj q x = .inl ⟨x, hx⟩ from dite_eq_left hx)
        (show splitIsoToObj q y = .inr ⟨y, hy1⟩ from dite_eq_right hy)
        (show splitIsoToObj q z = .inr ⟨z, hz1⟩ from dite_eq_right hz)
        rfl rfl rfl (eComp SSet.{u} x y z) (by
          simp only [eqToHom_refl, tensorHom_id, id_whiskerRight, Category.comp_id, Category.id_comp]
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨h, g⟩
          change (eComp SSet.{u} x y z).app d (h, g) =
            ((mixedHomPresheaf q).action (⟨x, hx⟩, op ⟨z, hz1⟩) (⟨x, hx⟩, op ⟨y, hy1⟩)).app d
              (((eId SSet.{u} x).app d PUnit.unit, g), h)
          rw [mixedHomPresheaf_action_app, BimoduleCollage.eId_comp_app]) _ _ _
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨f, _⟩
      exact (backwardHom_empty q (by have := (q.obj x).down.isLt; omega) hy f).elim
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨f, _⟩
      exact (backwardHom_empty q (by have := (q.obj x).down.isLt; omega) hy f).elim
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, g⟩
      exact (backwardHom_empty q (by have := (q.obj y).down.isLt; omega) hz g).elim
    · simp only [dite_eq_right hx, dite_eq_right hy, dite_eq_right hz]
      have hx1 : (q.obj x).down = 1 := by have := (q.obj x).down.isLt; omega
      have hy1 : (q.obj y).down = 1 := by have := (q.obj y).down.isLt; omega
      have hz1 : (q.obj z).down = 1 := by have := (q.obj z).down.isLt; omega
      exact splitIsoTo_comp_helper q
        (show splitIsoToObj q x = .inr ⟨x, hx1⟩ from dite_eq_right hx)
        (show splitIsoToObj q y = .inr ⟨y, hy1⟩ from dite_eq_right hy)
        (show splitIsoToObj q z = .inr ⟨z, hz1⟩ from dite_eq_right hz)
        rfl rfl rfl (eComp SSet.{u} x y z)
        (by simp only [eqToHom_refl, tensorHom_id, id_whiskerRight, Category.comp_id, Category.id_comp]; rfl) _ _ _

def splitIso : E ≅ BimoduleCollage.cat (mixedHomPresheaf q) where
  hom := splitIsoTo q
  inv := splitIsoFrom q
  hom_inv_id := EnrichedFunctor.ext _ (fun x ↦ by
    change (splitIsoFrom q).obj (splitIsoToObj q x) = x
    by_cases h : (q.obj x).down = 0
    · have hx : splitIsoToObj q x = .inl ⟨x, h⟩ := dite_eq_left h; rw [hx]; rfl
    · have hx : splitIsoToObj q x = .inr ⟨x, by have := (q.obj x).down.isLt; omega⟩ := dite_eq_right h
      rw [hx]; rfl) (fun x y ↦ by
    change splitIsoToMap q x y ≫ (splitIsoFrom q).map _ _ ≫ eqToHom _ = 𝟙 _
    dsimp only [splitIsoToMap]
    by_cases hx : (q.obj x).down = 0 <;> by_cases hy : (q.obj y).down = 0
    · simp only [dite_eq_left hx, dite_eq_left hy]
      exact splitIsoFrom_map_inl_inl q hx hy
        (show splitIsoToObj q x = .inl ⟨x, hx⟩ from dite_eq_left hx)
        (show splitIsoToObj q y = .inl ⟨y, hy⟩ from dite_eq_left hy)
    · simp only [dite_eq_left hx, dite_eq_right hy]
      have hy1 : (q.obj y).down = 1 := by have := (q.obj y).down.isLt; omega
      exact splitIsoFrom_map_inl_inr q hx hy1
        (show splitIsoToObj q x = .inl ⟨x, hx⟩ from dite_eq_left hx)
        (show splitIsoToObj q y = .inr ⟨y, hy1⟩ from dite_eq_right hy)
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro f
      exact (backwardHom_empty q (by have := (q.obj x).down.isLt; omega) hy f).elim
    · simp only [dite_eq_right hx, dite_eq_right hy]
      have hx1 : (q.obj x).down = 1 := by have := (q.obj x).down.isLt; omega
      have hy1 : (q.obj y).down = 1 := by have := (q.obj y).down.isLt; omega
      exact splitIsoFrom_map_inr_inr q hx1 hy1
        (show splitIsoToObj q x = .inr ⟨x, hx1⟩ from dite_eq_right hx)
        (show splitIsoToObj q y = .inr ⟨y, hy1⟩ from dite_eq_right hy))
  inv_hom_id := EnrichedFunctor.ext _ (by
    rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · change splitIsoToObj q x = .inl ⟨x, hx⟩; exact dite_eq_left hx
    · change splitIsoToObj q y = .inr ⟨y, hy⟩
      have hne : (q.obj y).down ≠ 0 := by rw [hy]; decide
      exact dite_eq_right hne)
    (fun x y ↦ by
      change (splitIsoFrom q).map x y ≫ splitIsoToMap q _ _ ≫ eqToHom _ = 𝟙 _
      rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rcases y with ⟨y, hy⟩ | ⟨y, hy⟩
      · dsimp only [splitIsoFrom, splitIsoToMap]
        simp only [dite_eq_left hx, dite_eq_left hy, Category.id_comp]
        rw [eqToHom_trans, eqToHom_refl]; rfl
      · dsimp only [splitIsoFrom, splitIsoToMap]
        have hne : (q.obj y).down ≠ 0 := by rw [hy]; decide
        simp only [dite_eq_left hx, dite_eq_right hne, Category.id_comp]
        rw [eqToHom_trans, eqToHom_refl]; rfl
      · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro f
        exact (BimoduleCollage.empty_elim f).elim
      · dsimp only [splitIsoFrom, splitIsoToMap]
        have hnex : (q.obj x).down ≠ 0 := by rw [hx]; decide
        have hney : (q.obj y).down ≠ 0 := by rw [hy]; decide
        simp only [dite_eq_right hnex, dite_eq_right hney, Category.id_comp]
        rw [eqToHom_trans, eqToHom_refl]; rfl)

theorem splitIso_inv_proj :
    (splitIso q).inv ≫ q = BimoduleCollage.proj (mixedHomPresheaf q) := by
  apply EnrichedFunctor.ext _ (fun x ↦ by
    rcases x with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact ULift.ext hx
    · exact ULift.ext hy)
  intro x y
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro f
  cases x <;> cases y
  · exact (BimoduleCollage.intervalHom_subsingleton _ _ d).elim _ _
  · exact (BimoduleCollage.intervalHom_subsingleton _ _ d).elim _ _
  · exact (BimoduleCollage.empty_elim f).elim
  · exact (BimoduleCollage.intervalHom_subsingleton _ _ d).elim _ _

theorem splitIso_hom_proj :
    (splitIso q).hom ≫ BimoduleCollage.proj (mixedHomPresheaf q) = q := by
  rw [← splitIso_inv_proj, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end SimplicialOverInterval

/-! ## Section 4: Coherent realization of endpoint fibers and Kan replacement over `[1]` -/

section RealizeFibersAndKan

set_option backward.isDefEq.respectTransparency false

/-- The simplicial functor `C[X] ⟶ [1]` adjoint to `p ≫ intervalNerveIso.inv`. -/
def overInterval {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u})) :
    coherentRealization.obj X ⟶ intervalCat.{u} :=
  (coherentRealizationAdjunction.homEquiv X intervalCat.{u}).symm (p ≫ intervalNerveIso.inv)

theorem overInterval_comp {X Y : SSet.{u}} (f : X ⟶ Y) (p : Y ⟶ (Δ[1] : SSet.{u})) :
    coherentRealization.map f ≫ overInterval p = overInterval (f ≫ p) := by
  apply (coherentRealizationAdjunction.homEquiv X intervalCat.{u}).injective
  rw [Adjunction.homEquiv_naturality_left, overInterval, overInterval,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc]

theorem comp_eq_overInterval_iff {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u}))
    {E : SmallSimplicialCategory.{u}} (r : E ⟶ intervalCat.{u})
    (F : coherentRealization.obj X ⟶ E) :
    F ≫ r = overInterval p ↔
      coherentRealizationAdjunction.homEquiv X E F ≫
        simplicialNerveFunctor.map r ≫ intervalNerveIso.hom = p := by
  constructor
  · intro h
    have h' := congrArg (coherentRealizationAdjunction.homEquiv X intervalCat.{u}) h
    rw [Adjunction.homEquiv_naturality_right, overInterval, Equiv.apply_symm_apply] at h'
    rw [← Category.assoc, h', Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro h
    apply (coherentRealizationAdjunction.homEquiv X intervalCat.{u}).injective
    rw [Adjunction.homEquiv_naturality_right, overInterval, Equiv.apply_symm_apply]
    rw [← h, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem counit_proj_eq_overInterval {A B : SmallSimplicialCategory.{u}}
    (P : SimplicialPresheaf (SimplicialCategoryProduct.obj A (NativeCoherentOpposite.O B))) :
    coherentRealizationAdjunction.counit.app (BimoduleCollage.cat P) ≫ BimoduleCollage.proj P =
      overInterval (BimoduleCollage.nerveProj P) := by
  rw [comp_eq_overInterval_iff]
  have htri : coherentRealizationAdjunction.homEquiv
      (simplicialNerveFunctor.obj (BimoduleCollage.cat P)) (BimoduleCollage.cat P)
      (coherentRealizationAdjunction.counit.app (BimoduleCollage.cat P)) =
      𝟙 (simplicialNerveFunctor.obj (BimoduleCollage.cat P)) := by
    rw [Adjunction.homEquiv_unit]
    exact coherentRealizationAdjunction.right_triangle_components (BimoduleCollage.cat P)
  change coherentRealizationAdjunction.homEquiv
    (simplicialNerveFunctor.obj (BimoduleCollage.cat P)) (BimoduleCollage.cat P)
    (coherentRealizationAdjunction.counit.app (BimoduleCollage.cat P)) ≫ _ = _
  rw [htri, Category.id_comp]

theorem overInterval_const_obj {X : SSet.{u}} (k : Fin 2)
    (x : coherentRealization.obj X) :
    ((overInterval (stdSimplex.isTerminalObj₀.from X ≫
      SSet.const (stdSimplex.obj₀Equiv.symm k))).obj x).down = k := by
  let constCat : SmallSimplicialCategory.{u} :=
    discreteSimplicialCategory (Cat.of PUnit.{u + 1})
  let incl : constCat ⟶ intervalCat.{u} :=
    discreteSimplicialMap (((Functor.const PUnit.{u + 1}).obj (ULift.up k)).toCatHom)
  let σ₀ : (simplicialNerveFunctor.obj constCat).obj (op ⦋0⦌) :=
    discreteNerveChain (ComposableArrows.mk₀ PUnit.unit)
  have hconst : (stdSimplex.isTerminalObj₀.from X ≫
      SSet.const (stdSimplex.obj₀Equiv.symm k)) =
      coherentRealizationAdjunction.homEquiv X constCat
        (coherentRealization.map (stdSimplex.isTerminalObj₀.from X) ≫
          (coherentRealizationAdjunction.homEquiv (Δ[0] : SSet.{u}) constCat).symm
            (SSet.yonedaEquiv.symm σ₀)) ≫
        simplicialNerveFunctor.map incl ≫ intervalNerveIso.hom := by
    rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply, Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have happ : (simplicialNerveFunctor.map incl ≫ intervalNerveIso.hom).app (op ⦋0⦌) σ₀ =
        intervalNerveIso.hom.app (op ⦋0⦌) (σ₀ ≫ incl) := rfl
    rw [happ]
    symm
    have hconst_app : SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm k) :
        (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) := rfl
    rw [hconst_app]
    exact BimoduleCollage.intervalNerveIso_hom_const k _ _ (fun _ ↦ rfl)
  have hfac := (comp_eq_overInterval_iff _ incl _).2 hconst.symm
  have hx := congrArg (fun F : coherentRealization.obj X ⟶ intervalCat.{u} ↦ (F.obj x).down) hfac
  exact hx.symm

/-- The terminal discrete simplicial category `{*}`. -/
abbrev ptCat : SmallSimplicialCategory.{u} :=
  discreteSimplicialCategory (Cat.of PUnit.{u + 1})

def toPtCat (C : SmallSimplicialCategory.{u}) : C ⟶ ptCat.{u} where
  obj _ := PUnit.unit
  map _ _ :=
    { app := fun _ ↦ ↾fun _ ↦ 𝟙 PUnit.unit
      naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
  map_id _ := by apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _; rfl
  map_comp _ _ _ := by apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _; rfl

theorem ptCat_hom_subsingleton (x y : ptCat.{u}) (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((x ⟶[SSet.{u}] y).obj d) := by
  change Subsingleton ((show PUnit.{u + 1} from x) ⟶ (show PUnit.{u + 1} from y))
  infer_instance

theorem toPtCat_unique {C : SmallSimplicialCategory.{u}} (F : C ⟶ ptCat.{u}) :
    F = toPtCat C := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro f
  exact (ptCat_hom_subsingleton _ _ d).elim _ _

/-- The terminal simplicial presheaf on `A × Bᵒᵖ`. -/
def termPresheaf (A B : SmallSimplicialCategory.{u}) :
    SimplicialPresheaf (SimplicialCategoryProduct.obj A (NativeCoherentOpposite.O B)) :=
  SimplicialPresheaf.ofAction
    (fun _ ↦ 𝟙_ SSet.{u})
    (fun _ _ ↦ toUnit _)
    (fun _ ↦ toUnit_unique _ _)
    (fun _ _ _ ↦ toUnit_unique _ _)

def toTermPresheaf {A B A' B' : SmallSimplicialCategory.{u}}
    (P : SimplicialPresheaf (SimplicialCategoryProduct.obj A (NativeCoherentOpposite.O B)))
    (F : A ⟶ A') (G : B ⟶ B') :
    SimplicialPresheafDiagram.mk P ⟶
      (SimplicialPresheafDiagram.restrict
        (SimplicialCategoryProduct.map F (NativeCoherentOpposite.opHom G))).obj
        ⟨termPresheaf A' B'⟩ :=
  SimplicialPresheaf.Transformation.ofAction (fun _ ↦ toUnit _) (fun _ _ ↦ toUnit_unique _ _)

abbrev rightCone (A : SmallSimplicialCategory.{u}) : SmallSimplicialCategory.{u} :=
  BimoduleCollage.cat (termPresheaf A ptCat.{u})

abbrev leftCone (B : SmallSimplicialCategory.{u}) : SmallSimplicialCategory.{u} :=
  BimoduleCollage.cat (termPresheaf ptCat.{u} B)

/-- Extend `g : D₀ ⟶ A` uniquely to `D ⟶ rightCone A` over `[1]`. -/
def rightConeExtend {D : SmallSimplicialCategory.{u}} (q : D ⟶ intervalCat.{u})
    {A : SmallSimplicialCategory.{u}} (g : fiberCat q 0 ⟶ A) : D ⟶ rightCone A :=
  (splitIso q).hom ≫ BimoduleCollage.map (mixedHomPresheaf q) g (toPtCat (fiberCat q 1))
    (toTermPresheaf (mixedHomPresheaf q) g (toPtCat (fiberCat q 1)))

theorem rightConeExtend_proj {D : SmallSimplicialCategory.{u}} (q : D ⟶ intervalCat.{u})
    {A : SmallSimplicialCategory.{u}} (g : fiberCat q 0 ⟶ A) :
    rightConeExtend q g ≫ BimoduleCollage.proj (termPresheaf A ptCat.{u}) = q := by
  dsimp only [rightConeExtend]
  rw [Category.assoc, BimoduleCollage.map_proj, splitIso_hom_proj]

theorem enrichedFunctor_congr_map {C D : SmallSimplicialCategory.{u}}
    {F G : C ⟶ D} (h : F = G) (x y : C) :
    F.map x y ≫ eqToHom (by rw [h]) = G.map x y := by
  subst h; exact Category.comp_id _

theorem collage_map_inl_helper {A B A' B' : SmallSimplicialCategory.{u}}
    (P : SimplicialPresheaf (SimplicialCategoryProduct.obj A (NativeCoherentOpposite.O B)))
    {P' : SimplicialPresheaf (SimplicialCategoryProduct.obj A' (NativeCoherentOpposite.O B'))}
    (F : A ⟶ A') (G : B ⟶ B')
    (α : SimplicialPresheafDiagram.mk P ⟶
      (SimplicialPresheafDiagram.restrict (SimplicialCategoryProduct.map F
        (NativeCoherentOpposite.opHom G))).obj ⟨P'⟩)
    {t₁ t₂ : A} {u₁ u₂ : BimoduleCollage.cat P}
    (h1 : u₁ = .inl t₁) (h2 : u₂ = .inl t₂)
    (e₁ : (t₁ ⟶[SSet.{u}] t₂) = (u₁ ⟶[SSet.{u}] u₂))
    (e₂ : ((BimoduleCollage.map P F G α).obj u₁ ⟶[SSet.{u}] (BimoduleCollage.map P F G α).obj u₂) =
      (F.obj t₁ ⟶[SSet.{u}] F.obj t₂)) :
    (eqToHom e₁ ≫ (BimoduleCollage.map P F G α).map u₁ u₂) ≫ eqToHom e₂ = F.map t₁ t₂ := by
  subst h1; subst h2
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

theorem collage_map_inr_helper {A B A' B' : SmallSimplicialCategory.{u}}
    (P : SimplicialPresheaf (SimplicialCategoryProduct.obj A (NativeCoherentOpposite.O B)))
    {P' : SimplicialPresheaf (SimplicialCategoryProduct.obj A' (NativeCoherentOpposite.O B'))}
    (F : A ⟶ A') (G : B ⟶ B')
    (α : SimplicialPresheafDiagram.mk P ⟶
      (SimplicialPresheafDiagram.restrict (SimplicialCategoryProduct.map F
        (NativeCoherentOpposite.opHom G))).obj ⟨P'⟩)
    {t₁ t₂ : B} {u₁ u₂ : BimoduleCollage.cat P}
    (h1 : u₁ = .inr t₁) (h2 : u₂ = .inr t₂)
    (e₁ : (t₁ ⟶[SSet.{u}] t₂) = (u₁ ⟶[SSet.{u}] u₂))
    (e₂ : ((BimoduleCollage.map P F G α).obj u₁ ⟶[SSet.{u}] (BimoduleCollage.map P F G α).obj u₂) =
      (G.obj t₁ ⟶[SSet.{u}] G.obj t₂)) :
    (eqToHom e₁ ≫ (BimoduleCollage.map P F G α).map u₁ u₂) ≫ eqToHom e₂ = G.map t₁ t₂ := by
  subst h1; subst h2
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

theorem fiberIncl_comp_rightConeExtend {D : SmallSimplicialCategory.{u}}
    (q : D ⟶ intervalCat.{u}) {A : SmallSimplicialCategory.{u}} (g : fiberCat q 0 ⟶ A) :
    fiberIncl q 0 ≫ rightConeExtend q g = g ≫ BimoduleCollage.inl (termPresheaf A ptCat.{u}) := by
  have hObj : ∀ t : fiberCat q 0, (fiberIncl q 0 ≫ rightConeExtend q g).obj t = .inl (g.obj t) := fun t ↦ by
    change (BimoduleCollage.map (mixedHomPresheaf q) g (toPtCat (fiberCat q 1))
      (toTermPresheaf (mixedHomPresheaf q) g (toPtCat (fiberCat q 1)))).obj
      (splitIsoToObj q t.val) = .inl (g.obj t)
    have ht : splitIsoToObj q t.val = .inl t := dite_eq_left t.property
    rw [ht]; rfl
  refine EnrichedFunctor.ext _ hObj (fun t₁ t₂ ↦ ?_)
  change (𝟙 _ ≫ splitIsoToMap q t₁.val t₂.val ≫
    (BimoduleCollage.map (mixedHomPresheaf q) g (toPtCat (fiberCat q 1))
      (toTermPresheaf (mixedHomPresheaf q) g (toPtCat (fiberCat q 1)))).map _ _) ≫ eqToHom _ =
    g.map t₁ t₂ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  dsimp only [splitIsoToMap]
  simp only [dite_eq_left t₁.property, dite_eq_left t₂.property]
  exact collage_map_inl_helper (mixedHomPresheaf q) g (toPtCat (fiberCat q 1))
    (toTermPresheaf (mixedHomPresheaf q) g (toPtCat (fiberCat q 1)))
    (dite_eq_left t₁.property) (dite_eq_left t₂.property) _ _

/-- Restrict `F : D ⟶ rightCone A` over `[1]` to `D₀ ⟶ A`. -/
def rightConeRestrict {D : SmallSimplicialCategory.{u}} {q : D ⟶ intervalCat.{u}}
    {A : SmallSimplicialCategory.{u}} (F : D ⟶ rightCone A)
    (hF : F ≫ BimoduleCollage.proj (termPresheaf A ptCat.{u}) = q) : fiberCat q 0 ⟶ A := by
  have h0 (x : fiberCat q 0) : ∃ a : A, F.obj x.val = .inl a := by
    rcases h : F.obj x.val with a | b
    · exact ⟨a, rfl⟩
    · have hq := congrArg (fun k : D ⟶ intervalCat.{u} ↦ (k.obj x.val).down) hF
      change ((BimoduleCollage.proj _).obj (F.obj x.val)).down = (q.obj x.val).down at hq
      rw [h, x.property] at hq
      change (1 : Fin 2) = 0 at hq
      exact absurd hq (by decide)
  choose aObj haObj using h0
  exact
    { obj := aObj
      map := fun x y ↦ F.map x.val y.val ≫
        eqToHom (congrArg₂ (fun u v : rightCone A ↦ (u ⟶[SSet.{u}] v)) (haObj x) (haObj y))
      map_id := fun x ↦ by
        change (eId SSet.{u} x.val ≫ F.map x.val x.val) ≫ eqToHom _ = eId SSet.{u} (aObj x)
        rw [F.map_id]
        exact BimoduleCollage.transport_id_eq (C := rightCone A) (haObj x)
      map_comp := fun x y z ↦ by
        change (eComp SSet.{u} x.val y.val z.val ≫ F.map x.val z.val) ≫ eqToHom _ = _
        rw [F.map_comp, Category.assoc,
          BimoduleCollage.transport_comp_eq (C := rightCone A) (haObj x) (haObj y) (haObj z),
          ← tensorHom_comp_tensorHom_assoc]
        rfl }

theorem rightConeRestrict_inl {D : SmallSimplicialCategory.{u}} {q : D ⟶ intervalCat.{u}}
    {A : SmallSimplicialCategory.{u}} (F : D ⟶ rightCone A)
    (hF : F ≫ BimoduleCollage.proj (termPresheaf A ptCat.{u}) = q) :
    rightConeRestrict F hF ≫ BimoduleCollage.inl (termPresheaf A ptCat.{u}) = fiberIncl q 0 ≫ F := by
  have h0 (x : fiberCat q 0) : ∃ a : A, F.obj x.val = .inl a := by
    rcases h : F.obj x.val with a | b
    · exact ⟨a, rfl⟩
    · have hq := congrArg (fun k : D ⟶ intervalCat.{u} ↦ (k.obj x.val).down) hF
      change ((BimoduleCollage.proj _).obj (F.obj x.val)).down = (q.obj x.val).down at hq
      rw [h, x.property] at hq; change (1 : Fin 2) = 0 at hq; exact absurd hq (by decide)
  refine EnrichedFunctor.ext _ (fun x ↦ (Classical.choose_spec (h0 x)).symm) (fun x y ↦ ?_)
  change ((F.map x.val y.val ≫ eqToHom _) ≫ 𝟙 _) ≫ eqToHom _ = 𝟙 _ ≫ F.map x.val y.val
  rw [Category.comp_id, Category.id_comp]
  exact BimoduleCollage.cancel_eqToHom_eq _ _ _

theorem rightCone_ext {D : SmallSimplicialCategory.{u}} {q : D ⟶ intervalCat.{u}}
    {A : SmallSimplicialCategory.{u}} {F₁ F₂ : D ⟶ rightCone A}
    (hF₁ : F₁ ≫ BimoduleCollage.proj (termPresheaf A ptCat.{u}) = q)
    (hF₂ : F₂ ≫ BimoduleCollage.proj (termPresheaf A ptCat.{u}) = q)
    (h : fiberIncl q 0 ≫ F₁ = fiberIncl q 0 ≫ F₂) : F₁ = F₂ := by
  have h1 (F : D ⟶ rightCone A) (hF : F ≫ BimoduleCollage.proj (termPresheaf A ptCat.{u}) = q)
      (x : D) (hx : (q.obj x).down ≠ 0) : F.obj x = .inr PUnit.unit := by
    rcases hFx : F.obj x with a | b
    · have hq := congrArg (fun k : D ⟶ intervalCat.{u} ↦ (k.obj x).down) hF
      change ((BimoduleCollage.proj _).obj (F.obj x)).down = (q.obj x).down at hq
      rw [hFx] at hq; change (0 : Fin 2) = (q.obj x).down at hq; exact absurd hq.symm hx
    · rfl
  have h0 (F : D ⟶ rightCone A) (hF : F ≫ BimoduleCollage.proj (termPresheaf A ptCat.{u}) = q)
      (x : D) (hx : (q.obj x).down = 0) : ∃ a : A, F.obj x = .inl a := by
    rcases hFx : F.obj x with a | b
    · exact ⟨a, rfl⟩
    · have hq := congrArg (fun k : D ⟶ intervalCat.{u} ↦ (k.obj x).down) hF
      change ((BimoduleCollage.proj _).obj (F.obj x)).down = (q.obj x).down at hq
      rw [hFx, hx] at hq; change (1 : Fin 2) = 0 at hq; exact absurd hq (by decide)
  have hObj : ∀ x : D, F₁.obj x = F₂.obj x := fun x ↦ by
    by_cases hx : (q.obj x).down = 0
    · exact congrArg (fun k : fiberCat q 0 ⟶ rightCone A ↦ k.obj ⟨x, hx⟩) h
    · exact (h1 F₁ hF₁ x hx).trans (h1 F₂ hF₂ x hx).symm
  refine EnrichedFunctor.ext _ hObj (fun x y ↦ ?_)
  by_cases hx : (q.obj x).down = 0 <;> by_cases hy : (q.obj y).down = 0
  · have hmap := enrichedFunctor_congr_map h ⟨x, hx⟩ ⟨y, hy⟩
    change (𝟙 _ ≫ F₁.map x y) ≫ eqToHom _ = 𝟙 _ ≫ F₂.map x y at hmap
    simpa only [Category.id_comp] using hmap
  · obtain ⟨a, ha⟩ := h0 F₂ hF₂ x hx
    have hb := h1 F₂ hF₂ y hy
    have hT : IsTerminal (F₂.obj x ⟶[SSet.{u}] F₂.obj y) := by
      rw [ha, hb]; exact CartesianMonoidalCategory.isTerminalTensorUnit
    exact hT.hom_ext _ _
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro f
    exact (backwardHom_empty q (by have := (q.obj x).down.isLt; omega) hy f).elim
  · have hbx := h1 F₂ hF₂ x hx; have hby := h1 F₂ hF₂ y hy
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro f
    have hsub : Subsingleton ((F₂.obj x ⟶[SSet.{u}] F₂.obj y).obj d) := by
      rw [hbx, hby]; exact ptCat_hom_subsingleton _ _ d
    exact hsub.elim _ _

/-- Enriched functors `D ⟶ rightCone A` over `[1]` biject canonically with `D₀ ⟶ A`. -/
def rightConeHomEquiv {D : SmallSimplicialCategory.{u}} (q : D ⟶ intervalCat.{u})
    (A : SmallSimplicialCategory.{u}) :
    { F : D ⟶ rightCone A // F ≫ BimoduleCollage.proj (termPresheaf A ptCat.{u}) = q } ≃
      (fiberCat q 0 ⟶ A) where
  toFun F := rightConeRestrict F.1 F.2
  invFun g := ⟨rightConeExtend q g, rightConeExtend_proj q g⟩
  left_inv F := Subtype.ext (rightCone_ext (rightConeExtend_proj q _) F.2
    ((fiberIncl_comp_rightConeExtend q _).trans (rightConeRestrict_inl F.1 F.2)))
  right_inv g := by
    have hcomp := (rightConeRestrict_inl (rightConeExtend q g) (rightConeExtend_proj q g)).trans
      (fiberIncl_comp_rightConeExtend q g)
    have hObj : ∀ x, (rightConeRestrict (rightConeExtend q g) (rightConeExtend_proj q g)).obj x =
        g.obj x := fun x ↦ Sum.inl.inj (congrArg (fun k ↦ k.obj x) hcomp)
    refine EnrichedFunctor.ext _ hObj (fun x y ↦ ?_)
    have hm := enrichedFunctor_congr_map hcomp x y
    change (_ ≫ 𝟙 _) ≫ eqToHom _ = g.map x y ≫ 𝟙 _ at hm
    simpa only [Category.comp_id] using hm

/-- Extend `g : D₁ ⟶ B` uniquely to `D ⟶ leftCone B` over `[1]`. -/
def leftConeExtend {D : SmallSimplicialCategory.{u}} (q : D ⟶ intervalCat.{u})
    {B : SmallSimplicialCategory.{u}} (g : fiberCat q 1 ⟶ B) : D ⟶ leftCone B :=
  (splitIso q).hom ≫ BimoduleCollage.map (mixedHomPresheaf q) (toPtCat (fiberCat q 0)) g
    (toTermPresheaf (mixedHomPresheaf q) (toPtCat (fiberCat q 0)) g)

theorem leftConeExtend_proj {D : SmallSimplicialCategory.{u}} (q : D ⟶ intervalCat.{u})
    {B : SmallSimplicialCategory.{u}} (g : fiberCat q 1 ⟶ B) :
    leftConeExtend q g ≫ BimoduleCollage.proj (termPresheaf ptCat.{u} B) = q := by
  dsimp only [leftConeExtend]
  rw [Category.assoc, BimoduleCollage.map_proj, splitIso_hom_proj]

theorem fiberIncl_comp_leftConeExtend {D : SmallSimplicialCategory.{u}}
    (q : D ⟶ intervalCat.{u}) {B : SmallSimplicialCategory.{u}} (g : fiberCat q 1 ⟶ B) :
    fiberIncl q 1 ≫ leftConeExtend q g = g ≫ BimoduleCollage.inr (termPresheaf ptCat.{u} B) := by
  have hObj : ∀ t : fiberCat q 1, (fiberIncl q 1 ≫ leftConeExtend q g).obj t = .inr (g.obj t) := fun t ↦ by
    change (BimoduleCollage.map (mixedHomPresheaf q) (toPtCat (fiberCat q 0)) g
      (toTermPresheaf (mixedHomPresheaf q) (toPtCat (fiberCat q 0)) g)).obj
      (splitIsoToObj q t.val) = .inr (g.obj t)
    have hne : (q.obj t.val).down ≠ 0 := by rw [t.property]; decide
    have ht : splitIsoToObj q t.val = .inr t := dite_eq_right hne
    rw [ht]; rfl
  refine EnrichedFunctor.ext _ hObj (fun t₁ t₂ ↦ ?_)
  change (𝟙 _ ≫ splitIsoToMap q t₁.val t₂.val ≫
    (BimoduleCollage.map (mixedHomPresheaf q) (toPtCat (fiberCat q 0)) g
      (toTermPresheaf (mixedHomPresheaf q) (toPtCat (fiberCat q 0)) g)).map _ _) ≫ eqToHom _ =
    g.map t₁ t₂ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  have hne₁ : (q.obj t₁.val).down ≠ 0 := by rw [t₁.property]; decide
  have hne₂ : (q.obj t₂.val).down ≠ 0 := by rw [t₂.property]; decide
  dsimp only [splitIsoToMap]
  simp only [dite_eq_right hne₁, dite_eq_right hne₂]
  exact collage_map_inr_helper (mixedHomPresheaf q) (toPtCat (fiberCat q 0)) g
    (toTermPresheaf (mixedHomPresheaf q) (toPtCat (fiberCat q 0)) g)
    (dite_eq_right hne₁) (dite_eq_right hne₂) _ _

/-- Restrict `F : D ⟶ leftCone B` over `[1]` to `D₁ ⟶ B`. -/
def leftConeRestrict {D : SmallSimplicialCategory.{u}} {q : D ⟶ intervalCat.{u}}
    {B : SmallSimplicialCategory.{u}} (F : D ⟶ leftCone B)
    (hF : F ≫ BimoduleCollage.proj (termPresheaf ptCat.{u} B) = q) : fiberCat q 1 ⟶ B := by
  have h1 (x : fiberCat q 1) : ∃ b : B, F.obj x.val = .inr b := by
    rcases h : F.obj x.val with a | b
    · have hq := congrArg (fun k : D ⟶ intervalCat.{u} ↦ (k.obj x.val).down) hF
      change ((BimoduleCollage.proj _).obj (F.obj x.val)).down = (q.obj x.val).down at hq
      rw [h, x.property] at hq
      change (0 : Fin 2) = 1 at hq
      exact absurd hq (by decide)
    · exact ⟨b, rfl⟩
  choose bObj hbObj using h1
  exact
    { obj := bObj
      map := fun x y ↦ F.map x.val y.val ≫
        eqToHom (congrArg₂ (fun u v : leftCone B ↦ (u ⟶[SSet.{u}] v)) (hbObj x) (hbObj y))
      map_id := fun x ↦ by
        change (eId SSet.{u} x.val ≫ F.map x.val x.val) ≫ eqToHom _ = eId SSet.{u} (bObj x)
        rw [F.map_id]
        exact BimoduleCollage.transport_id_eq (C := leftCone B) (hbObj x)
      map_comp := fun x y z ↦ by
        change (eComp SSet.{u} x.val y.val z.val ≫ F.map x.val z.val) ≫ eqToHom _ = _
        rw [F.map_comp, Category.assoc,
          BimoduleCollage.transport_comp_eq (C := leftCone B) (hbObj x) (hbObj y) (hbObj z),
          ← tensorHom_comp_tensorHom_assoc]
        rfl }

theorem leftConeRestrict_inr {D : SmallSimplicialCategory.{u}} {q : D ⟶ intervalCat.{u}}
    {B : SmallSimplicialCategory.{u}} (F : D ⟶ leftCone B)
    (hF : F ≫ BimoduleCollage.proj (termPresheaf ptCat.{u} B) = q) :
    leftConeRestrict F hF ≫ BimoduleCollage.inr (termPresheaf ptCat.{u} B) = fiberIncl q 1 ≫ F := by
  have h1 (x : fiberCat q 1) : ∃ b : B, F.obj x.val = .inr b := by
    rcases h : F.obj x.val with a | b
    · have hq := congrArg (fun k : D ⟶ intervalCat.{u} ↦ (k.obj x.val).down) hF
      change ((BimoduleCollage.proj _).obj (F.obj x.val)).down = (q.obj x.val).down at hq
      rw [h, x.property] at hq; change (0 : Fin 2) = 1 at hq; exact absurd hq (by decide)
    · exact ⟨b, rfl⟩
  refine EnrichedFunctor.ext _ (fun x ↦ (Classical.choose_spec (h1 x)).symm) (fun x y ↦ ?_)
  change ((F.map x.val y.val ≫ eqToHom _) ≫ 𝟙 _) ≫ eqToHom _ = 𝟙 _ ≫ F.map x.val y.val
  rw [Category.comp_id, Category.id_comp]
  exact BimoduleCollage.cancel_eqToHom_eq _ _ _

theorem leftCone_ext {D : SmallSimplicialCategory.{u}} {q : D ⟶ intervalCat.{u}}
    {B : SmallSimplicialCategory.{u}} {F₁ F₂ : D ⟶ leftCone B}
    (hF₁ : F₁ ≫ BimoduleCollage.proj (termPresheaf ptCat.{u} B) = q)
    (hF₂ : F₂ ≫ BimoduleCollage.proj (termPresheaf ptCat.{u} B) = q)
    (h : fiberIncl q 1 ≫ F₁ = fiberIncl q 1 ≫ F₂) : F₁ = F₂ := by
  have h0 (F : D ⟶ leftCone B) (hF : F ≫ BimoduleCollage.proj (termPresheaf ptCat.{u} B) = q)
      (x : D) (hx : (q.obj x).down = 0) : F.obj x = .inl PUnit.unit := by
    rcases hFx : F.obj x with a | b
    · rfl
    · have hq := congrArg (fun k : D ⟶ intervalCat.{u} ↦ (k.obj x).down) hF
      change ((BimoduleCollage.proj _).obj (F.obj x)).down = (q.obj x).down at hq
      rw [hFx, hx] at hq; change (1 : Fin 2) = 0 at hq; exact absurd hq (by decide)
  have h1 (F : D ⟶ leftCone B) (hF : F ≫ BimoduleCollage.proj (termPresheaf ptCat.{u} B) = q)
      (x : D) (hx : (q.obj x).down ≠ 0) : ∃ b : B, F.obj x = .inr b := by
    rcases hFx : F.obj x with a | b
    · have hq := congrArg (fun k : D ⟶ intervalCat.{u} ↦ (k.obj x).down) hF
      change ((BimoduleCollage.proj _).obj (F.obj x)).down = (q.obj x).down at hq
      rw [hFx] at hq; change (0 : Fin 2) = (q.obj x).down at hq; exact absurd hq.symm hx
    · exact ⟨b, rfl⟩
  have hObj : ∀ x : D, F₁.obj x = F₂.obj x := fun x ↦ by
    by_cases hx : (q.obj x).down = 0
    · exact (h0 F₁ hF₁ x hx).trans (h0 F₂ hF₂ x hx).symm
    · have hx1 : (q.obj x).down = 1 := by have := (q.obj x).down.isLt; omega
      exact congrArg (fun k : fiberCat q 1 ⟶ leftCone B ↦ k.obj ⟨x, hx1⟩) h
  refine EnrichedFunctor.ext _ hObj (fun x y ↦ ?_)
  by_cases hx : (q.obj x).down = 0 <;> by_cases hy : (q.obj y).down = 0
  · have hax := h0 F₂ hF₂ x hx; have hay := h0 F₂ hF₂ y hy
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro f
    have hsub : Subsingleton ((F₂.obj x ⟶[SSet.{u}] F₂.obj y).obj d) := by
      rw [hax, hay]; exact ptCat_hom_subsingleton _ _ d
    exact hsub.elim _ _
  · have ha := h0 F₂ hF₂ x hx
    obtain ⟨b, hb⟩ := h1 F₂ hF₂ y hy
    have hT : IsTerminal (F₂.obj x ⟶[SSet.{u}] F₂.obj y) := by
      rw [ha, hb]; exact CartesianMonoidalCategory.isTerminalTensorUnit
    exact hT.hom_ext _ _
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro f
    exact (backwardHom_empty q (by have := (q.obj x).down.isLt; omega) hy f).elim
  · have hx1 : (q.obj x).down = 1 := by have := (q.obj x).down.isLt; omega
    have hy1 : (q.obj y).down = 1 := by have := (q.obj y).down.isLt; omega
    have hmap := enrichedFunctor_congr_map h ⟨x, hx1⟩ ⟨y, hy1⟩
    change (𝟙 _ ≫ F₁.map x y) ≫ eqToHom _ = 𝟙 _ ≫ F₂.map x y at hmap
    simpa only [Category.id_comp] using hmap

/-- Enriched functors `D ⟶ leftCone B` over `[1]` biject canonically with `D₁ ⟶ B`. -/
def leftConeHomEquiv {D : SmallSimplicialCategory.{u}} (q : D ⟶ intervalCat.{u})
    (B : SmallSimplicialCategory.{u}) :
    { F : D ⟶ leftCone B // F ≫ BimoduleCollage.proj (termPresheaf ptCat.{u} B) = q } ≃
      (fiberCat q 1 ⟶ B) where
  toFun F := leftConeRestrict F.1 F.2
  invFun g := ⟨leftConeExtend q g, leftConeExtend_proj q g⟩
  left_inv F := Subtype.ext (leftCone_ext (leftConeExtend_proj q _) F.2
    ((fiberIncl_comp_leftConeExtend q _).trans (leftConeRestrict_inr F.1 F.2)))
  right_inv g := by
    have hcomp := (leftConeRestrict_inr (leftConeExtend q g) (leftConeExtend_proj q g)).trans
      (fiberIncl_comp_leftConeExtend q g)
    have hObj : ∀ x, (leftConeRestrict (leftConeExtend q g) (leftConeExtend_proj q g)).obj x =
        g.obj x := fun x ↦ Sum.inr.inj (congrArg (fun k ↦ k.obj x) hcomp)
    refine EnrichedFunctor.ext _ hObj (fun x y ↦ ?_)
    have hm := enrichedFunctor_congr_map hcomp x y
    change (_ ≫ 𝟙 _) ≫ eqToHom _ = g.map x y ≫ 𝟙 _ at hm
    simpa only [Category.comp_id] using hm

/-- An interval embedding `ι : ⦋m⦌ ⟶ ⦋n⦌` (`i ↦ offset + i`) identifies `C[Δ[m]]` with the
corresponding fiber subcategory of `C[Δ[n]]` over `[1]`. -/
def intervalOp (n m offset : ℕ) (h : offset + m ≤ n) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i ↦ ⟨offset + i.val, by have := i.isLt; omega⟩
      monotone' := fun _ _ hle ↦ Nat.add_le_add_left hle offset }

def intervalThickeningTo {n m offset : ℕ} (h : offset + m ≤ n)
    (q : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ intervalCat.{u}) (k : Fin 2)
    (hq : ∀ j : Fin (n + 1), (q.obj ⟨⟨j⟩⟩).down = k ↔ offset ≤ j.val ∧ j.val ≤ offset + m) :
    cosimplicialThickening.{u}.obj ⦋m⦌ ⟶ fiberCat q k where
  obj i := ⟨(cosimplicialThickening.map (intervalOp n m offset h)).obj i,
    (hq _).2 ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.le_of_lt_succ i.as.down.isLt) _⟩⟩
  map i j := (cosimplicialThickening.map (intervalOp n m offset h)).map i j
  map_id i := (cosimplicialThickening.map (intervalOp n m offset h)).map_id i
  map_comp i j l := (cosimplicialThickening.map (intervalOp n m offset h)).map_comp i j l

def intervalThickeningIso {n m offset : ℕ} (h : offset + m ≤ n)
    (q : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ intervalCat.{u}) (k : Fin 2)
    (hq : ∀ j : Fin (n + 1), (q.obj ⟨⟨j⟩⟩).down = k ↔ offset ≤ j.val ∧ j.val ≤ offset + m) :
    cosimplicialThickening.{u}.obj ⦋m⦌ ≅ fiberCat q k := by
  let ι := intervalOp n m offset h
  let f : ULift.{u} (Fin (m + 1)) →o ULift.{u} (Fin (n + 1)) := ι.toOrderHom.uliftMap
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    apply ULift.ext; apply Fin.ext
    have hval := congrArg (fun t : ULift.{u} (Fin (n + 1)) ↦ t.down.val) hij
    change offset + i.down.val = offset + j.down.val at hval
    omega
  let toFun := intervalThickeningTo h q k hq
  let invObj : fiberCat q k → cosimplicialThickening.{u}.obj ⦋m⦌ := fun x ↦
    let hx := (hq x.val.as.down).1 x.property
    SimplicialThickening.mk (ULift.up ⟨x.val.as.down.val - offset, by
      show x.val.as.down.val - offset < m + 1; omega⟩)
  have hInvTo : ∀ i, invObj (toFun.obj i) = i := fun i ↦ by
    apply congrArg SimplicialThickening.mk; apply ULift.ext; apply Fin.ext
    change (offset + i.as.down.val) - offset = i.as.down.val; omega
  have hToInv : ∀ x, toFun.obj (invObj x) = x := fun x ↦ by
    apply Subtype.ext; apply congrArg SimplicialThickening.mk; apply ULift.ext; apply Fin.ext
    have hx := (hq x.val.as.down).1 x.property
    change offset + (x.val.as.down.val - offset) = x.val.as.down.val; omega
  let hPullPath (x y : fiberCat q k) (p : SimplicialThickening.Path x.val.as y.val.as) :
      SimplicialThickening.Path (invObj x).as (invObj y).as :=
    { I := f ⁻¹' p.I
      left := by
        have hfx : f (invObj x).as = x.val.as := by
          apply ULift.ext; apply Fin.ext
          have hx := (hq x.val.as.down).1 x.property
          change offset + (x.val.as.down.val - offset) = x.val.as.down.val; omega
        change f (invObj x).as ∈ p.I; rw [hfx]; exact p.left
      right := by
        have hfy : f (invObj y).as = y.val.as := by
          apply ULift.ext; apply Fin.ext
          have hy := (hq y.val.as.down).1 y.property
          change offset + (y.val.as.down.val - offset) = y.val.as.down.val; omega
        change f (invObj y).as ∈ p.I; rw [hfy]; exact p.right
      left_le := fun t ht ↦ by
        have hx := (hq x.val.as.down).1 x.property
        have hle : x.val.as ≤ f t := p.left_le (f t) ht
        change x.val.as.down.val ≤ offset + t.down.val at hle
        change x.val.as.down.val - offset ≤ t.down.val; omega
      le_right := fun t ht ↦ by
        have hy := (hq y.val.as.down).1 y.property
        have hle : f t ≤ y.val.as := p.le_right (f t) ht
        change offset + t.down.val ≤ y.val.as.down.val at hle
        change t.down.val ≤ y.val.as.down.val - offset; omega }
  let pullFunctor (x y : fiberCat q k) :
      SimplicialThickening.Path x.val.as y.val.as ⥤
        SimplicialThickening.Path (invObj x).as (invObj y).as :=
    { obj := hPullPath x y
      map := fun {p₁ p₂} α ↦ ⟨⟨⟨fun a ht ↦ α.1.1.1 (show f a ∈ p₁.I from ht)⟩⟩⟩ }
  let invFun : fiberCat q k ⟶ cosimplicialThickening.{u}.obj ⦋m⦌ :=
    { obj := invObj
      map := fun x y ↦ nerveMap (pullFunctor x y)
      map_id := fun x ↦ by
        apply NatTrans.ext; funext s; apply ConcreteCategory.hom_ext; intro _
        apply nerve.ext_of_isThin (C := SimplicialThickening.Path (invObj x).as (invObj x).as)
        funext t; apply SimplicialThickening.Path.ext
        ext a
        have hfx : f (invObj x).as = x.val.as := by
          apply ULift.ext; apply Fin.ext
          have hx := (hq x.val.as.down).1 x.property
          change offset + (x.val.as.down.val - offset) = x.val.as.down.val; omega
        change f a = x.val.as ↔ a = (invObj x).as
        rw [← hfx]; exact hf_inj.eq_iff
      map_comp := fun x y z ↦ by
        apply NatTrans.ext; funext s; apply ConcreteCategory.hom_ext; rintro ⟨p, r⟩
        apply nerve.ext_of_isThin (C := SimplicialThickening.Path (invObj x).as (invObj z).as)
        funext t; apply SimplicialThickening.Path.ext
        change f ⁻¹' ((p.obj t).I ∪ (r.obj t).I) = f ⁻¹' (p.obj t).I ∪ f ⁻¹' (r.obj t).I
        exact Set.preimage_union }
  refine
    { hom := toFun
      inv := invFun
      hom_inv_id := EnrichedFunctor.ext _ hInvTo (fun i j ↦ ?_)
      inv_hom_id := EnrichedFunctor.ext _ hToInv (fun x y ↦ ?_) }
  · apply NatTrans.ext; funext s; apply ConcreteCategory.hom_ext; intro p
    apply nerve.ext_of_isThin (C := SimplicialThickening.Path i.as j.as)
    funext t; apply SimplicialThickening.Path.ext
    have hI := NativeCoherentOpposite.pathCast_I
      (congrArg SimplicialThickening.as (hInvTo i))
      (congrArg SimplicialThickening.as (hInvTo j))
      (((toFun.map i j ≫ invFun.map (toFun.obj i) (toFun.obj j)).app s) p) t
    refine hI.trans ?_
    change f ⁻¹' (f '' (p.obj t).I) = (p.obj t).I
    exact Set.preimage_image_eq _ hf_inj
  · apply NatTrans.ext; funext s; apply ConcreteCategory.hom_ext; intro p
    apply nerve.ext_of_isThin (C := SimplicialThickening.Path x.val.as y.val.as)
    funext t; apply SimplicialThickening.Path.ext
    have hI := NativeCoherentOpposite.pathCast_I
      (congrArg (fun w : fiberCat q k ↦ w.val.as) (hToInv x))
      (congrArg (fun w : fiberCat q k ↦ w.val.as) (hToInv y))
      (((invFun.map x y ≫ toFun.map (invObj x) (invObj y)).app s) p) t
    refine hI.trans ?_
    change f '' (f ⁻¹' (p.obj t).I) = (p.obj t).I
    apply Set.image_preimage_eq_iff.2
    intro a ha
    have hxa : x.val.as ≤ a := (p.obj t).left_le a ha
    have hay : a ≤ y.val.as := (p.obj t).le_right a ha
    have hx := (hq x.val.as.down).1 x.property
    have hy := (hq y.val.as.down).1 y.property
    change x.val.as.down.val ≤ a.down.val at hxa
    change a.down.val ≤ y.val.as.down.val at hay
    refine ⟨ULift.up ⟨a.down.val - offset, by omega⟩, ?_⟩
    apply ULift.ext; apply Fin.ext
    change offset + (a.down.val - offset) = a.down.val; omega

theorem intervalThickeningIso_hom_incl {n m offset : ℕ} (h : offset + m ≤ n)
    (q : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ intervalCat.{u}) (k : Fin 2)
    (hq : ∀ j : Fin (n + 1), (q.obj ⟨⟨j⟩⟩).down = k ↔ offset ≤ j.val ∧ j.val ≤ offset + m) :
    (intervalThickeningIso h q k hq).hom ≫ fiberIncl q k =
      cosimplicialThickening.map (intervalOp n m offset h) :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
    change (_ ≫ 𝟙 _) ≫ 𝟙 _ = _; simp only [Category.comp_id]; rfl)

theorem fin2_zero_segment {n : ℕ} (c : ComposableArrows (ULift.{u} (Fin 2)) n)
    (h : ∃ j : Fin (n + 1), (c.obj j).down = 0) :
    ∃ (k : ℕ) (_ : k ≤ n), ∀ j : Fin (n + 1), (c.obj j).down = 0 ↔ j.val ≤ k := by
  classical
  let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun j ↦ (c.obj j).down = 0)
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  let m := S.max' hS
  refine ⟨m.val, Nat.le_of_lt_succ m.isLt, fun j ↦ ⟨fun hj ↦ ?_, fun hle ↦ ?_⟩⟩
  · exact Finset.le_max' S j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  · have hm : (c.obj m).down = 0 := (Finset.mem_filter.1 (Finset.max'_mem S hS)).2
    have hmon : c.obj j ≤ c.obj m := leOfHom (c.map (homOfLE hle))
    change (c.obj j).down ≤ (c.obj m).down at hmon
    rw [hm] at hmon
    exact Fin.eq_of_val_eq (Nat.eq_zero_of_le_zero hmon)

theorem fin2_one_segment {n : ℕ} (c : ComposableArrows (ULift.{u} (Fin 2)) n)
    (h : ∃ j : Fin (n + 1), (c.obj j).down = 1) :
    ∃ (r : ℕ) (_ : r ≤ n), ∀ j : Fin (n + 1), (c.obj j).down = 1 ↔ r ≤ j.val := by
  classical
  let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun j ↦ (c.obj j).down = 1)
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  let r := S.min' hS
  refine ⟨r.val, Nat.le_of_lt_succ r.isLt, fun j ↦ ⟨fun hj ↦ ?_, fun hle ↦ ?_⟩⟩
  · exact Finset.min'_le S j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  · have hr : (c.obj r).down = 1 := (Finset.mem_filter.1 (Finset.min'_mem S hS)).2
    have hmon : c.obj r ≤ c.obj j := leOfHom (c.map (homOfLE hle))
    change (c.obj r).down ≤ (c.obj j).down at hmon
    rw [hr] at hmon
    have hlt := (c.obj j).down.isLt
    exact Fin.ext (by omega)

def fiberSimplexOfConst {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u})) (k : Fin 2)
    {d : SimplexCategoryᵒᵖ} (x : X.obj d)
    (hx : ∀ i : Fin (d.unop.len + 1),
      ((SSet.stdSimplex.isoNerve.{u} 1).hom.app d (p.app d x)).obj i = ULift.up k) :
    (correspondenceFiber p k).obj d :=
  SSet.yonedaEquiv
    (pullback.lift (SSet.yonedaEquiv.symm x) (stdSimplex.isTerminalObj₀.from _) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hinj : Function.Injective ((SSet.stdSimplex.isoNerve.{u} 1).hom.app d) :=
        (isIso_iff_bijective _).1 inferInstance |>.1
      apply hinj
      apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      rw [hx i]
      change ULift.up k = (((SSet.const (stdSimplex.obj₀Equiv.symm k) ≫
        (SSet.stdSimplex.isoNerve.{u} 1).hom).app d _).obj i)
      rw [SSet.const_comp]; rfl))

theorem fiberSimplexOfConst_fst {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u})) (k : Fin 2)
    {d : SimplexCategoryᵒᵖ} (x : X.obj d)
    (hx : ∀ i : Fin (d.unop.len + 1),
      ((SSet.stdSimplex.isoNerve.{u} 1).hom.app d (p.app d x)).obj i = ULift.up k) :
    (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm k))).app d
      (fiberSimplexOfConst p k x hx) = x := by
  dsimp only [fiberSimplexOfConst]
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

theorem fiberSimplex_ext {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u})) (k : Fin 2)
    {d : SimplexCategoryᵒᵖ} {z₁ z₂ : (correspondenceFiber p k).obj d}
    (h : (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm k))).app d z₁ =
      (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm k))).app d z₂) :
    z₁ = z₂ := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact h
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

theorem mono_const_vertex (k : Fin 2) :
    Mono (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
  ⟨fun {_} f g _ ↦ stdSimplex.isTerminalObj₀.hom_ext f g⟩

theorem inl_comp_injective {A B : SmallSimplicialCategory.{u}}
    (P : SimplicialPresheaf (SimplicialCategoryProduct.obj A (NativeCoherentOpposite.O B)))
    {d : SimplexCategoryᵒᵖ} {u₁ u₂ : cosimplicialThickening.obj d.unop ⟶ A}
    (hu : u₁ ≫ BimoduleCollage.inl P = u₂ ≫ BimoduleCollage.inl P) : u₁ = u₂ := by
  have hpull : (BimoduleCollage.fiberZeroIso P).hom.app d u₁ =
      (BimoduleCollage.fiberZeroIso P).hom.app d u₂ := by
    apply fiberSimplex_ext
    rw [sset_comp_app_eq (BimoduleCollage.fiberZeroIso_hom_fst P),
      sset_comp_app_eq (BimoduleCollage.fiberZeroIso_hom_fst P)]
    exact hu
  exact ((isIso_iff_bijective _).1 inferInstance).1 hpull

theorem inr_comp_injective {A B : SmallSimplicialCategory.{u}}
    (P : SimplicialPresheaf (SimplicialCategoryProduct.obj A (NativeCoherentOpposite.O B)))
    {d : SimplexCategoryᵒᵖ} {u₁ u₂ : cosimplicialThickening.obj d.unop ⟶ B}
    (hu : u₁ ≫ BimoduleCollage.inr P = u₂ ≫ BimoduleCollage.inr P) : u₁ = u₂ := by
  have hpull : (BimoduleCollage.fiberOneIso P).hom.app d u₁ =
      (BimoduleCollage.fiberOneIso P).hom.app d u₂ := by
    apply fiberSimplex_ext
    rw [sset_comp_app_eq (BimoduleCollage.fiberOneIso_hom_fst P),
      sset_comp_app_eq (BimoduleCollage.fiberOneIso_hom_fst P)]
    exact hu
  exact ((isIso_iff_bijective _).1 inferInstance).1 hpull

/-- Maps `X ⟶ N(rightCone A)` over `Δ[1]` biject canonically with maps `X₀ ⟶ N(A)`. -/
def rightConeNerveEquiv {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u}))
    (A : SmallSimplicialCategory.{u}) :
    { f : X ⟶ simplicialNerveFunctor.obj (rightCone A) //
        f ≫ BimoduleCollage.nerveProj (termPresheaf A ptCat.{u}) = p } ≃
      (correspondenceFiber p 0 ⟶ simplicialNerveFunctor.obj A) := by
  classical
  let v₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let toFun : { f : X ⟶ simplicialNerveFunctor.obj (rightCone A) //
        f ≫ BimoduleCollage.nerveProj (termPresheaf A ptCat.{u}) = p } →
      (correspondenceFiber p 0 ⟶ simplicialNerveFunctor.obj A) := fun f ↦
    pullback.lift (pullback.fst p v₀ ≫ f.1) (pullback.snd p v₀)
      (by rw [Category.assoc, f.2]; exact pullback.condition) ≫
    (BimoduleCollage.fiberZeroIso (termPresheaf A ptCat.{u})).inv
  have htoFun_comp : ∀ (f : { f : X ⟶ simplicialNerveFunctor.obj (rightCone A) //
      f ≫ BimoduleCollage.nerveProj (termPresheaf A ptCat.{u}) = p }),
      toFun f ≫ simplicialNerveFunctor.map (BimoduleCollage.inl (termPresheaf A ptCat.{u})) =
        pullback.fst p v₀ ≫ f.1 := fun f ↦ by
    dsimp only [toFun]
    rw [← BimoduleCollage.fiberZeroIso_hom_fst, Category.assoc, Iso.inv_hom_id_assoc,
      pullback.lift_fst]
  let mkSimplex (g : correspondenceFiber p 0 ⟶ simplicialNerveFunctor.obj A)
      (d : SimplexCategoryᵒᵖ) (x : X.obj d) :
      { σ : cosimplicialThickening.obj d.unop ⟶ rightCone A //
          σ ≫ BimoduleCollage.proj (termPresheaf A ptCat.{u}) =
            discreteNerveChain ((SSet.stdSimplex.isoNerve.{u} 1).hom.app d (p.app d x)) } :=
    let c := (SSet.stdSimplex.isoNerve.{u} 1).hom.app d (p.app d x)
    let qα := discreteNerveChain c
    if h : ∃ j : Fin (d.unop.len + 1), (c.obj j).down = 0 then
      let k := (fin2_zero_segment c h).choose
      let hk : 0 + k ≤ d.unop.len := by simpa only [Nat.zero_add] using (fin2_zero_segment c h).choose_spec.choose
      let hseg : ∀ j : Fin (d.unop.len + 1), (c.obj j).down = 0 ↔ j.val ≤ k :=
        (fin2_zero_segment c h).choose_spec.choose_spec
      let ι : ⦋k⦌ ⟶ d.unop := intervalOp d.unop.len k 0 hk
      let eIso : cosimplicialThickening.obj ⦋k⦌ ≅ fiberCat qα 0 :=
        intervalThickeningIso (n := d.unop.len) (m := k) (offset := 0) hk qα 0 (fun j ↦ by
          change (c.obj j).down = 0 ↔ 0 ≤ j.val ∧ j.val ≤ 0 + k
          simpa [Nat.zero_add] using hseg j)
      let x₀ : (correspondenceFiber p 0).obj (op ⦋k⦌) :=
        fiberSimplexOfConst p 0 (X.map ι.op x) (fun i ↦ by
          have hnat := sset_naturality_apply (p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom) ι.op x
          change (((p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom).app (op ⦋k⦌) (X.map ι.op x)).obj i) = _
          rw [hnat]; apply ULift.ext
          refine (hseg (ι.toOrderHom i)).2 ?_
          change 0 + i.val ≤ k
          have hi : i.val < k + 1 := i.isLt
          omega)
      (rightConeHomEquiv qα A).symm (eIso.inv ≫ g.app (op ⦋k⦌) x₀)
    else
      (rightConeHomEquiv qα A).symm
        { obj := fun t ↦ (h ⟨t.val.as.down, t.property⟩).elim
          map := fun t _ ↦ (h ⟨t.val.as.down, t.property⟩).elim
          map_id := fun t ↦ (h ⟨t.val.as.down, t.property⟩).elim
          map_comp := fun t _ _ ↦ (h ⟨t.val.as.down, t.property⟩).elim }
  have hmk_restrict (g : correspondenceFiber p 0 ⟶ simplicialNerveFunctor.obj A)
      (d : SimplexCategoryᵒᵖ) (x : X.obj d) (m : ℕ) (θ : ⦋m⦌ ⟶ d.unop)
      (hθ : ∀ i : Fin (m + 1),
        ((SSet.stdSimplex.isoNerve.{u} 1).hom.app (op ⦋m⦌) (p.app (op ⦋m⦌) (X.map θ.op x))).obj i =
          ULift.up 0) :
      cosimplicialThickening.map θ ≫ (mkSimplex g d x).1 =
        g.app (op ⦋m⦌) (fiberSimplexOfConst p 0 (X.map θ.op x) hθ) ≫
          BimoduleCollage.inl (termPresheaf A ptCat.{u}) := by
    let c := (SSet.stdSimplex.isoNerve.{u} 1).hom.app d (p.app d x)
    let qα := discreteNerveChain c
    have hθ0 (i : Fin (m + 1)) : (c.obj (θ.toOrderHom i)).down = 0 := by
      have hnat := sset_naturality_apply (p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom) θ.op x
      have hi := hθ i
      change (((p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom).app (op ⦋m⦌) (X.map θ.op x)).obj i) = _ at hi
      rw [hnat] at hi
      exact congrArg ULift.down hi
    have hex : ∃ j : Fin (d.unop.len + 1), (c.obj j).down = 0 := ⟨θ.toOrderHom 0, hθ0 0⟩
    dsimp only [mkSimplex]
    rw [dite_eq_left hex]
    let k := (fin2_zero_segment c hex).choose
    have hk : 0 + k ≤ d.unop.len := by simpa only [Nat.zero_add] using (fin2_zero_segment c hex).choose_spec.choose
    let hseg := (fin2_zero_segment c hex).choose_spec.choose_spec
    let ι : ⦋k⦌ ⟶ d.unop := intervalOp d.unop.len k 0 hk
    let θ' : ⦋m⦌ ⟶ ⦋k⦌ := SimplexCategory.mkHom
      { toFun := fun i ↦ ⟨(θ.toOrderHom i).val, Nat.lt_succ_of_le ((hseg _).1 (hθ0 i))⟩
        monotone' := fun _ _ hle ↦ θ.toOrderHom.monotone hle }
    have hfac : θ' ≫ ι = θ := by
      ext i
      change 0 + (θ.toOrderHom i).val = (θ.toOrderHom i).val
      exact Nat.zero_add _
    have hq_iff : ∀ j : Fin (d.unop.len + 1), (qα.obj ⟨⟨j⟩⟩).down = 0 ↔ 0 ≤ j.val ∧ j.val ≤ 0 + k :=
      fun j ↦ by
        have hj : (c.obj j).down = 0 ↔ j.val ≤ k := hseg j
        change (c.obj j).down = 0 ↔ 0 ≤ j.val ∧ j.val ≤ 0 + k
        simpa only [Nat.zero_add, zero_le, true_and] using hj
    let eIso := intervalThickeningIso (n := d.unop.len) (m := k) (offset := 0) hk qα 0 hq_iff
    have hθ_eq : cosimplicialThickening.map θ =
        cosimplicialThickening.map θ' ≫ eIso.hom ≫ fiberIncl qα 0 := by
      rw [intervalThickeningIso_hom_incl hk qα 0 hq_iff, ← cosimplicialThickening.map_comp, hfac]
    rw [hθ_eq, Category.assoc, Category.assoc]
    change cosimplicialThickening.map θ' ≫ eIso.hom ≫
      (fiberIncl qα 0 ≫ rightConeExtend qα (eIso.inv ≫ g.app (op ⦋k⦌) _)) = _
    rw [fiberIncl_comp_rightConeExtend, Category.assoc, Iso.hom_inv_id_assoc]
    have hι0 : ∀ i : Fin ((op ⦋k⦌).unop.len + 1),
        ((SSet.stdSimplex.isoNerve.{u} 1).hom.app (op ⦋k⦌)
          (p.app (op ⦋k⦌) (X.map ι.op x))).obj i = ULift.up 0 := fun i ↦ by
      have hnat := sset_naturality_apply (p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom) ι.op x
      change (((p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom).app (op ⦋k⦌) (X.map ι.op x)).obj i) = _
      rw [hnat]; apply ULift.ext
      refine (hseg (ι.toOrderHom i)).2 ?_
      change 0 + i.val ≤ k; have hi : i.val < k + 1 := i.isLt; omega
    have hx₀_map : (correspondenceFiber p 0).map θ'.op
        (fiberSimplexOfConst p 0 (X.map ι.op x) hι0) =
        fiberSimplexOfConst p 0 (X.map θ.op x) hθ := by
      apply fiberSimplex_ext
      rw [sset_naturality_apply (pullback.fst p _), fiberSimplexOfConst_fst, fiberSimplexOfConst_fst,
        ← sset_map_comp_apply, ← op_comp, hfac]
    have hgnat := sset_naturality_apply g θ'.op (fiberSimplexOfConst p 0 (X.map ι.op x) hι0)
    rw [hx₀_map] at hgnat
    rw [← Category.assoc]
    exact congrArg (· ≫ BimoduleCollage.inl (termPresheaf A ptCat.{u})) hgnat.symm
  let invFun (g : correspondenceFiber p 0 ⟶ simplicialNerveFunctor.obj A) :
      { f : X ⟶ simplicialNerveFunctor.obj (rightCone A) //
          f ≫ BimoduleCollage.nerveProj (termPresheaf A ptCat.{u}) = p } :=
    ⟨{ app := fun d ↦ ↾fun x ↦ (mkSimplex g d x).1
       naturality := fun d₁ d₂ θ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        let c₂ := (SSet.stdSimplex.isoNerve.{u} 1).hom.app d₂ (p.app d₂ (X.map θ x))
        let q₂ := discreteNerveChain c₂
        have hover₁ := (mkSimplex g d₂ (X.map θ x)).2
        have hover₂ : (cosimplicialThickening.map θ.unop ≫ (mkSimplex g d₁ x).1) ≫
            BimoduleCollage.proj (termPresheaf A ptCat.{u}) = q₂ := by
          rw [Category.assoc, (mkSimplex g d₁ x).2]
          apply EnrichedFunctor.ext _ (fun i ↦ ?_) (fun _ _ ↦ by
            apply NatTrans.ext; funext s; apply ConcreteCategory.hom_ext; intro _
            exact (BimoduleCollage.intervalHom_subsingleton _ _ s).elim _ _)
          have hnat := sset_naturality_apply (p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom) θ x
          change ((SSet.stdSimplex.isoNerve.{u} 1).hom.app d₁ (p.app d₁ x)).obj
            (θ.unop.toOrderHom i.as.down) = c₂.obj i.as.down
          exact (congrArg (fun k : ComposableArrows (ULift.{u} (Fin 2)) d₂.unop.len ↦
            k.obj i.as.down) hnat).symm
        apply rightCone_ext hover₁ hover₂
        by_cases h₂ : ∃ j : Fin (d₂.unop.len + 1), (c₂.obj j).down = 0
        · obtain ⟨m, hm₀, hseg⟩ := fin2_zero_segment c₂ h₂
          have hm : 0 + m ≤ d₂.unop.len := by simpa only [Nat.zero_add] using hm₀
          let ι₂ : ⦋m⦌ ⟶ d₂.unop := intervalOp d₂.unop.len m 0 hm
          have hq₂ : ∀ j : Fin (d₂.unop.len + 1), (q₂.obj ⟨⟨j⟩⟩).down = 0 ↔ 0 ≤ j.val ∧ j.val ≤ 0 + m :=
            fun j ↦ by change (c₂.obj j).down = 0 ↔ 0 ≤ j.val ∧ j.val ≤ 0 + m; simpa [Nat.zero_add] using hseg j
          let e₂ := intervalThickeningIso (n := d₂.unop.len) (m := m) (offset := 0) hm q₂ 0 hq₂
          rw [← cancel_epi e₂.hom, ← Category.assoc, ← Category.assoc,
            intervalThickeningIso_hom_incl hm q₂ 0 hq₂,
            ← Category.assoc, ← cosimplicialThickening.map_comp]
          have hι₂0 : ∀ i : Fin (m + 1),
              ((SSet.stdSimplex.isoNerve.{u} 1).hom.app (op ⦋m⦌)
                (p.app (op ⦋m⦌) (X.map ι₂.op (X.map θ x)))).obj i = ULift.up 0 := fun i ↦ by
            have hnat := sset_naturality_apply (p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom) ι₂.op (X.map θ x)
            change (((p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom).app (op ⦋m⦌)
              (X.map ι₂.op (X.map θ x))).obj i) = _
            rw [hnat]; apply ULift.ext
            refine (hseg (ι₂.toOrderHom i)).2 ?_
            change 0 + i.val ≤ m; have hi : i.val < m + 1 := i.isLt; omega
          have hcomp0 : ∀ i : Fin (m + 1),
              ((SSet.stdSimplex.isoNerve.{u} 1).hom.app (op ⦋m⦌)
                (p.app (op ⦋m⦌) (X.map (ι₂ ≫ θ.unop).op x))).obj i = ULift.up 0 := fun i ↦ by
            rw [op_comp, sset_map_comp_apply]; exact hι₂0 i
          rw [hmk_restrict g d₂ (X.map θ x) m ι₂ hι₂0,
            hmk_restrict g d₁ x m (ι₂ ≫ θ.unop) hcomp0]
          congr 2
          apply fiberSimplex_ext
          rw [fiberSimplexOfConst_fst, fiberSimplexOfConst_fst, op_comp, sset_map_comp_apply]; rfl
        · refine EnrichedFunctor.ext _ (fun t ↦ (h₂ ⟨t.val.as.down, t.property⟩).elim)
            (fun t _ ↦ (h₂ ⟨t.val.as.down, t.property⟩).elim) },
      by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        have hinj : Function.Injective ((SSet.stdSimplex.isoNerve.{u} 1).hom.app d) :=
          (isIso_iff_bijective _).1 inferInstance |>.1
        apply hinj
        apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        change ((SSet.stdSimplex.isoNerve.{u} 1).hom.app d
          (intervalNerveIso.hom.app d ((mkSimplex g d x).1 ≫ BimoduleCollage.proj _))).obj i = _
        rw [BimoduleCollage.intervalNerveIso_hom_obj, (mkSimplex g d x).2]; rfl⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro f
    apply Subtype.ext
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    let c := (SSet.stdSimplex.isoNerve.{u} 1).hom.app d (p.app d x)
    let qα := discreteNerveChain c
    have hf_over : f.1.app d x ≫ BimoduleCollage.proj (termPresheaf A ptCat.{u}) = qα := by
      have h1 : (BimoduleCollage.nerveProj (termPresheaf A ptCat.{u})).app d (f.1.app d x) =
          p.app d x := sset_comp_app_eq f.2 x
      have hobj_all : ∀ i, (f.1.app d x ≫ BimoduleCollage.proj (termPresheaf A ptCat.{u})).obj i =
          qα.obj i := fun i ↦ by
        have hobj := BimoduleCollage.intervalNerveIso_hom_obj
          (f.1.app d x ≫ BimoduleCollage.proj (termPresheaf A ptCat.{u})) i.as.down
        have hi_eq : (⟨⟨i.as.down⟩⟩ : cosimplicialThickening.obj d.unop) = i := rfl
        rw [hi_eq] at hobj
        exact hobj.symm.trans (congrArg (fun t ↦ ((SSet.stdSimplex.isoNerve.{u} 1).hom.app d t).obj i.as.down) h1)
      exact EnrichedFunctor.ext _ hobj_all (fun _ _ ↦ by
        apply NatTrans.ext; funext s; apply ConcreteCategory.hom_ext; intro _
        exact (BimoduleCollage.intervalHom_subsingleton _ _ s).elim _ _)
    apply rightCone_ext (mkSimplex (toFun f) d x).2 hf_over
    by_cases h0 : ∃ j : Fin (d.unop.len + 1), (c.obj j).down = 0
    · obtain ⟨m, hm₀, hseg⟩ := fin2_zero_segment c h0
      have hm : 0 + m ≤ d.unop.len := by simpa only [Nat.zero_add] using hm₀
      let ι : ⦋m⦌ ⟶ d.unop := intervalOp d.unop.len m 0 hm
      have hq : ∀ j : Fin (d.unop.len + 1), (qα.obj ⟨⟨j⟩⟩).down = 0 ↔ 0 ≤ j.val ∧ j.val ≤ 0 + m :=
        fun j ↦ by change (c.obj j).down = 0 ↔ 0 ≤ j.val ∧ j.val ≤ 0 + m; simpa [Nat.zero_add] using hseg j
      let eIso := intervalThickeningIso (n := d.unop.len) (m := m) (offset := 0) hm qα 0 hq
      rw [← cancel_epi eIso.hom, ← Category.assoc, ← Category.assoc,
        intervalThickeningIso_hom_incl hm qα 0 hq]
      have hι0 : ∀ i : Fin (m + 1),
          ((SSet.stdSimplex.isoNerve.{u} 1).hom.app (op ⦋m⦌)
            (p.app (op ⦋m⦌) (X.map ι.op x))).obj i = ULift.up 0 := fun i ↦ by
        have hnat := sset_naturality_apply (p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom) ι.op x
        change (((p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom).app (op ⦋m⦌) (X.map ι.op x)).obj i) = _
        rw [hnat]; apply ULift.ext
        refine (hseg (ι.toOrderHom i)).2 ?_
        change 0 + i.val ≤ m; have := i.isLt; omega
      rw [hmk_restrict (toFun f) d x m ι hι0]
      have hcomp := sset_comp_app_eq (htoFun_comp f) (fiberSimplexOfConst p 0 (X.map ι.op x) hι0)
      change (toFun f).app (op ⦋m⦌) (fiberSimplexOfConst p 0 (X.map ι.op x) hι0) ≫
        BimoduleCollage.inl (termPresheaf A ptCat.{u}) =
        f.1.app (op ⦋m⦌) ((pullback.fst p v₀).app (op ⦋m⦌)
          (fiberSimplexOfConst p 0 (X.map ι.op x) hι0)) at hcomp
      rw [fiberSimplexOfConst_fst] at hcomp
      exact hcomp.trans (sset_naturality_apply f.1 ι.op x)
    · refine EnrichedFunctor.ext _ (fun t ↦ (h0 ⟨t.val.as.down, t.property⟩).elim)
        (fun t _ ↦ (h0 ⟨t.val.as.down, t.property⟩).elim)
  · intro g
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    apply inl_comp_injective (termPresheaf A ptCat.{u})
    have hcomp := sset_comp_app_eq (htoFun_comp (invFun g)) z
    rw [simplicialNerveFunctor_map_app] at hcomp
    refine hcomp.trans ?_
    let x := (pullback.fst p v₀).app d z
    have hx0 : ∀ i : Fin (d.unop.len + 1),
        ((SSet.stdSimplex.isoNerve.{u} 1).hom.app d (p.app d (X.map (𝟙 d.unop).op x))).obj i =
          ULift.up 0 := fun i ↦ by
      rw [op_id, sset_map_id_apply, pullback_app_eq z]
      change (((v₀ ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom).app d _).obj i) = _
      rw [SSet.const_comp]; rfl
    have hres := hmk_restrict g d x d.unop.len (𝟙 d.unop) hx0
    rw [cosimplicialThickening.map_id, Category.id_comp] at hres
    refine hres.trans ?_
    congr 2
    apply fiberSimplex_ext
    rw [fiberSimplexOfConst_fst, op_id, sset_map_id_apply]

/-- Maps `X ⟶ N(leftCone B)` over `Δ[1]` biject canonically with maps `X₁ ⟶ N(B)`. -/
def leftConeNerveEquiv {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u}))
    (B : SmallSimplicialCategory.{u}) :
    { f : X ⟶ simplicialNerveFunctor.obj (leftCone B) //
        f ≫ BimoduleCollage.nerveProj (termPresheaf ptCat.{u} B) = p } ≃
      (correspondenceFiber p 1 ⟶ simplicialNerveFunctor.obj B) := by
  classical
  let v₁ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  let toFun : { f : X ⟶ simplicialNerveFunctor.obj (leftCone B) //
        f ≫ BimoduleCollage.nerveProj (termPresheaf ptCat.{u} B) = p } →
      (correspondenceFiber p 1 ⟶ simplicialNerveFunctor.obj B) := fun f ↦
    pullback.lift (pullback.fst p v₁ ≫ f.1) (pullback.snd p v₁)
      (by rw [Category.assoc, f.2]; exact pullback.condition) ≫
    (BimoduleCollage.fiberOneIso (termPresheaf ptCat.{u} B)).inv
  have htoFun_comp : ∀ (f : { f : X ⟶ simplicialNerveFunctor.obj (leftCone B) //
      f ≫ BimoduleCollage.nerveProj (termPresheaf ptCat.{u} B) = p }),
      toFun f ≫ simplicialNerveFunctor.map (BimoduleCollage.inr (termPresheaf ptCat.{u} B)) =
        pullback.fst p v₁ ≫ f.1 := fun f ↦ by
    dsimp only [toFun]
    rw [← BimoduleCollage.fiberOneIso_hom_fst, Category.assoc, Iso.inv_hom_id_assoc,
      pullback.lift_fst]
  let mkSimplex (g : correspondenceFiber p 1 ⟶ simplicialNerveFunctor.obj B)
      (d : SimplexCategoryᵒᵖ) (x : X.obj d) :
      { σ : cosimplicialThickening.obj d.unop ⟶ leftCone B //
          σ ≫ BimoduleCollage.proj (termPresheaf ptCat.{u} B) =
            discreteNerveChain ((SSet.stdSimplex.isoNerve.{u} 1).hom.app d (p.app d x)) } :=
    let c := (SSet.stdSimplex.isoNerve.{u} 1).hom.app d (p.app d x)
    let qα := discreteNerveChain c
    if h : ∃ j : Fin (d.unop.len + 1), (c.obj j).down = 1 then
      let r := (fin2_one_segment c h).choose
      let hr : r ≤ d.unop.len := (fin2_one_segment c h).choose_spec.choose
      let hseg : ∀ j : Fin (d.unop.len + 1), (c.obj j).down = 1 ↔ r ≤ j.val :=
        (fin2_one_segment c h).choose_spec.choose_spec
      let m := d.unop.len - r
      let hrm : r + m ≤ d.unop.len := by omega
      let ι : ⦋m⦌ ⟶ d.unop := intervalOp d.unop.len m r hrm
      let eIso : cosimplicialThickening.obj ⦋m⦌ ≅ fiberCat qα 1 :=
        intervalThickeningIso (n := d.unop.len) (m := m) (offset := r) hrm qα 1 (fun j ↦ by
          change (c.obj j).down = 1 ↔ r ≤ j.val ∧ j.val ≤ r + m
          have hlt := j.isLt
          exact (hseg j).trans ⟨fun hle ↦ ⟨hle, by omega⟩, fun hpair ↦ hpair.1⟩)
      let x₁ : (correspondenceFiber p 1).obj (op ⦋m⦌) :=
        fiberSimplexOfConst p 1 (X.map ι.op x) (fun i ↦ by
          have hnat := sset_naturality_apply (p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom) ι.op x
          change (((p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom).app (op ⦋m⦌) (X.map ι.op x)).obj i) = _
          rw [hnat]; apply ULift.ext
          refine (hseg (ι.toOrderHom i)).2 ?_
          change r ≤ r + i.val; omega)
      (leftConeHomEquiv qα B).symm (eIso.inv ≫ g.app (op ⦋m⦌) x₁)
    else
      (leftConeHomEquiv qα B).symm
        { obj := fun t ↦ (h ⟨t.val.as.down, t.property⟩).elim
          map := fun t _ ↦ (h ⟨t.val.as.down, t.property⟩).elim
          map_id := fun t ↦ (h ⟨t.val.as.down, t.property⟩).elim
          map_comp := fun t _ _ ↦ (h ⟨t.val.as.down, t.property⟩).elim }
  have hmk_restrict (g : correspondenceFiber p 1 ⟶ simplicialNerveFunctor.obj B)
      (d : SimplexCategoryᵒᵖ) (x : X.obj d) (m : ℕ) (θ : ⦋m⦌ ⟶ d.unop)
      (hθ : ∀ i : Fin (m + 1),
        ((SSet.stdSimplex.isoNerve.{u} 1).hom.app (op ⦋m⦌) (p.app (op ⦋m⦌) (X.map θ.op x))).obj i =
          ULift.up 1) :
      cosimplicialThickening.map θ ≫ (mkSimplex g d x).1 =
        g.app (op ⦋m⦌) (fiberSimplexOfConst p 1 (X.map θ.op x) hθ) ≫
          BimoduleCollage.inr (termPresheaf ptCat.{u} B) := by
    let c := (SSet.stdSimplex.isoNerve.{u} 1).hom.app d (p.app d x)
    let qα := discreteNerveChain c
    have hθ1 (i : Fin (m + 1)) : (c.obj (θ.toOrderHom i)).down = 1 := by
      have hnat := sset_naturality_apply (p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom) θ.op x
      have hi := hθ i
      change (((p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom).app (op ⦋m⦌) (X.map θ.op x)).obj i) = _ at hi
      rw [hnat] at hi
      exact congrArg ULift.down hi
    have hex : ∃ j : Fin (d.unop.len + 1), (c.obj j).down = 1 := ⟨θ.toOrderHom 0, hθ1 0⟩
    dsimp only [mkSimplex]
    rw [dite_eq_left hex]
    let r := (fin2_one_segment c hex).choose
    let hr := (fin2_one_segment c hex).choose_spec.choose
    let hseg := (fin2_one_segment c hex).choose_spec.choose_spec
    let k := d.unop.len - r
    have hrk : r + k ≤ d.unop.len := by omega
    let ι : ⦋k⦌ ⟶ d.unop := intervalOp d.unop.len k r hrk
    let θ' : ⦋m⦌ ⟶ ⦋k⦌ := SimplexCategory.mkHom
      { toFun := fun i ↦ ⟨(θ.toOrderHom i).val - r, by
          have := (θ.toOrderHom i).isLt; have := (hseg _).1 (hθ1 i); omega⟩
        monotone' := fun _ _ hle ↦ Nat.sub_le_sub_right (θ.toOrderHom.monotone hle) r }
    have hfac : θ' ≫ ι = θ := by
      ext i
      have hge := (hseg _).1 (hθ1 i)
      change r + ((θ.toOrderHom i).val - r) = (θ.toOrderHom i).val; omega
    have hq_iff : ∀ j : Fin (d.unop.len + 1), (qα.obj ⟨⟨j⟩⟩).down = 1 ↔ r ≤ j.val ∧ j.val ≤ r + k :=
      fun j ↦ by
        change (c.obj j).down = 1 ↔ r ≤ j.val ∧ j.val ≤ r + k
        have hlt := j.isLt
        exact (hseg j).trans ⟨fun hle ↦ ⟨hle, by omega⟩, fun hpair ↦ hpair.1⟩
    let eIso := intervalThickeningIso (n := d.unop.len) (m := k) (offset := r) hrk qα 1 hq_iff
    have hθ_eq : cosimplicialThickening.map θ =
        cosimplicialThickening.map θ' ≫ eIso.hom ≫ fiberIncl qα 1 := by
      rw [intervalThickeningIso_hom_incl hrk qα 1 hq_iff, ← cosimplicialThickening.map_comp, hfac]
    rw [hθ_eq, Category.assoc, Category.assoc]
    change cosimplicialThickening.map θ' ≫ eIso.hom ≫
      (fiberIncl qα 1 ≫ leftConeExtend qα (eIso.inv ≫ g.app (op ⦋k⦌) _)) = _
    rw [fiberIncl_comp_leftConeExtend, Category.assoc, Iso.hom_inv_id_assoc]
    have hι1 : ∀ i : Fin ((op ⦋k⦌).unop.len + 1),
        ((SSet.stdSimplex.isoNerve.{u} 1).hom.app (op ⦋k⦌)
          (p.app (op ⦋k⦌) (X.map ι.op x))).obj i = ULift.up 1 := fun i ↦ by
      have hnat := sset_naturality_apply (p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom) ι.op x
      change (((p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom).app (op ⦋k⦌) (X.map ι.op x)).obj i) = _
      rw [hnat]; apply ULift.ext
      refine (hseg (ι.toOrderHom i)).2 ?_
      change r ≤ r + i.val; omega
    have hx₁_map : (correspondenceFiber p 1).map θ'.op
        (fiberSimplexOfConst p 1 (X.map ι.op x) hι1) =
        fiberSimplexOfConst p 1 (X.map θ.op x) hθ := by
      apply fiberSimplex_ext
      rw [sset_naturality_apply (pullback.fst p _), fiberSimplexOfConst_fst, fiberSimplexOfConst_fst,
        ← sset_map_comp_apply, ← op_comp, hfac]
    have hgnat := sset_naturality_apply g θ'.op (fiberSimplexOfConst p 1 (X.map ι.op x) hι1)
    rw [hx₁_map] at hgnat
    rw [← Category.assoc]
    exact congrArg (· ≫ BimoduleCollage.inr (termPresheaf ptCat.{u} B)) hgnat.symm
  let invFun (g : correspondenceFiber p 1 ⟶ simplicialNerveFunctor.obj B) :
      { f : X ⟶ simplicialNerveFunctor.obj (leftCone B) //
          f ≫ BimoduleCollage.nerveProj (termPresheaf ptCat.{u} B) = p } :=
    ⟨{ app := fun d ↦ ↾fun x ↦ (mkSimplex g d x).1
       naturality := fun d₁ d₂ θ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        let c₂ := (SSet.stdSimplex.isoNerve.{u} 1).hom.app d₂ (p.app d₂ (X.map θ x))
        let q₂ := discreteNerveChain c₂
        have hover₁ := (mkSimplex g d₂ (X.map θ x)).2
        have hover₂ : (cosimplicialThickening.map θ.unop ≫ (mkSimplex g d₁ x).1) ≫
            BimoduleCollage.proj (termPresheaf ptCat.{u} B) = q₂ := by
          rw [Category.assoc, (mkSimplex g d₁ x).2]
          apply EnrichedFunctor.ext _ (fun i ↦ ?_) (fun _ _ ↦ by
            apply NatTrans.ext; funext s; apply ConcreteCategory.hom_ext; intro _
            exact (BimoduleCollage.intervalHom_subsingleton _ _ s).elim _ _)
          have hnat := sset_naturality_apply (p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom) θ x
          change ((SSet.stdSimplex.isoNerve.{u} 1).hom.app d₁ (p.app d₁ x)).obj
            (θ.unop.toOrderHom i.as.down) = c₂.obj i.as.down
          exact (congrArg (fun k : ComposableArrows (ULift.{u} (Fin 2)) d₂.unop.len ↦
            k.obj i.as.down) hnat).symm
        apply leftCone_ext hover₁ hover₂
        by_cases h₂ : ∃ j : Fin (d₂.unop.len + 1), (c₂.obj j).down = 1
        · obtain ⟨r, hr, hseg⟩ := fin2_one_segment c₂ h₂
          let m := d₂.unop.len - r
          have hrm : r + m ≤ d₂.unop.len := by omega
          let ι₂ : ⦋m⦌ ⟶ d₂.unop := intervalOp d₂.unop.len m r hrm
          have hq₂ : ∀ j : Fin (d₂.unop.len + 1), (q₂.obj ⟨⟨j⟩⟩).down = 1 ↔ r ≤ j.val ∧ j.val ≤ r + m :=
            fun j ↦ by
              change (c₂.obj j).down = 1 ↔ r ≤ j.val ∧ j.val ≤ r + m
              have hlt := j.isLt
              exact (hseg j).trans ⟨fun hle ↦ ⟨hle, by omega⟩, fun hpair ↦ hpair.1⟩
          let e₂ := intervalThickeningIso (n := d₂.unop.len) (m := m) (offset := r) hrm q₂ 1 hq₂
          rw [← cancel_epi e₂.hom, ← Category.assoc, ← Category.assoc,
            intervalThickeningIso_hom_incl hrm q₂ 1 hq₂,
            ← Category.assoc, ← cosimplicialThickening.map_comp]
          have hι₂1 : ∀ i : Fin (m + 1),
              ((SSet.stdSimplex.isoNerve.{u} 1).hom.app (op ⦋m⦌)
                (p.app (op ⦋m⦌) (X.map ι₂.op (X.map θ x)))).obj i = ULift.up 1 := fun i ↦ by
            have hnat := sset_naturality_apply (p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom) ι₂.op (X.map θ x)
            change (((p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom).app (op ⦋m⦌)
              (X.map ι₂.op (X.map θ x))).obj i) = _
            rw [hnat]; apply ULift.ext
            refine (hseg (ι₂.toOrderHom i)).2 ?_
            change r ≤ r + i.val; omega
          have hcomp1 : ∀ i : Fin (m + 1),
              ((SSet.stdSimplex.isoNerve.{u} 1).hom.app (op ⦋m⦌)
                (p.app (op ⦋m⦌) (X.map (ι₂ ≫ θ.unop).op x))).obj i = ULift.up 1 := fun i ↦ by
            rw [op_comp, sset_map_comp_apply]; exact hι₂1 i
          rw [hmk_restrict g d₂ (X.map θ x) m ι₂ hι₂1,
            hmk_restrict g d₁ x m (ι₂ ≫ θ.unop) hcomp1]
          congr 2
          apply fiberSimplex_ext
          rw [fiberSimplexOfConst_fst, fiberSimplexOfConst_fst, op_comp, sset_map_comp_apply]; rfl
        · refine EnrichedFunctor.ext _ (fun t ↦ (h₂ ⟨t.val.as.down, t.property⟩).elim)
            (fun t _ ↦ (h₂ ⟨t.val.as.down, t.property⟩).elim) },
      by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        have hinj : Function.Injective ((SSet.stdSimplex.isoNerve.{u} 1).hom.app d) :=
          (isIso_iff_bijective _).1 inferInstance |>.1
        apply hinj
        apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        change ((SSet.stdSimplex.isoNerve.{u} 1).hom.app d
          (intervalNerveIso.hom.app d ((mkSimplex g d x).1 ≫ BimoduleCollage.proj _))).obj i = _
        rw [BimoduleCollage.intervalNerveIso_hom_obj, (mkSimplex g d x).2]; rfl⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro f
    apply Subtype.ext
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    let c := (SSet.stdSimplex.isoNerve.{u} 1).hom.app d (p.app d x)
    let qα := discreteNerveChain c
    have hf_over : f.1.app d x ≫ BimoduleCollage.proj (termPresheaf ptCat.{u} B) = qα := by
      have h1 : (BimoduleCollage.nerveProj (termPresheaf ptCat.{u} B)).app d (f.1.app d x) =
          p.app d x := sset_comp_app_eq f.2 x
      have hobj_all : ∀ i, (f.1.app d x ≫ BimoduleCollage.proj (termPresheaf ptCat.{u} B)).obj i =
          qα.obj i := fun i ↦ by
        have hobj := BimoduleCollage.intervalNerveIso_hom_obj
          (f.1.app d x ≫ BimoduleCollage.proj (termPresheaf ptCat.{u} B)) i.as.down
        have hi_eq : (⟨⟨i.as.down⟩⟩ : cosimplicialThickening.obj d.unop) = i := rfl
        rw [hi_eq] at hobj
        exact hobj.symm.trans (congrArg (fun t ↦ ((SSet.stdSimplex.isoNerve.{u} 1).hom.app d t).obj i.as.down) h1)
      exact EnrichedFunctor.ext _ hobj_all (fun _ _ ↦ by
        apply NatTrans.ext; funext s; apply ConcreteCategory.hom_ext; intro _
        exact (BimoduleCollage.intervalHom_subsingleton _ _ s).elim _ _)
    apply leftCone_ext (mkSimplex (toFun f) d x).2 hf_over
    by_cases h1 : ∃ j : Fin (d.unop.len + 1), (c.obj j).down = 1
    · obtain ⟨r, hr, hseg⟩ := fin2_one_segment c h1
      let m := d.unop.len - r
      have hrm : r + m ≤ d.unop.len := by omega
      let ι : ⦋m⦌ ⟶ d.unop := intervalOp d.unop.len m r hrm
      have hq : ∀ j : Fin (d.unop.len + 1), (qα.obj ⟨⟨j⟩⟩).down = 1 ↔ r ≤ j.val ∧ j.val ≤ r + m :=
        fun j ↦ by
          change (c.obj j).down = 1 ↔ r ≤ j.val ∧ j.val ≤ r + m
          have hlt := j.isLt
          exact (hseg j).trans ⟨fun hle ↦ ⟨hle, by omega⟩, fun hpair ↦ hpair.1⟩
      let eIso := intervalThickeningIso (n := d.unop.len) (m := m) (offset := r) hrm qα 1 hq
      rw [← cancel_epi eIso.hom, ← Category.assoc, ← Category.assoc,
        intervalThickeningIso_hom_incl hrm qα 1 hq]
      have hι1 : ∀ i : Fin (m + 1),
          ((SSet.stdSimplex.isoNerve.{u} 1).hom.app (op ⦋m⦌)
            (p.app (op ⦋m⦌) (X.map ι.op x))).obj i = ULift.up 1 := fun i ↦ by
        have hnat := sset_naturality_apply (p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom) ι.op x
        change (((p ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom).app (op ⦋m⦌) (X.map ι.op x)).obj i) = _
        rw [hnat]; apply ULift.ext
        refine (hseg (ι.toOrderHom i)).2 ?_
        change r ≤ r + i.val; omega
      rw [hmk_restrict (toFun f) d x m ι hι1]
      have hcomp := sset_comp_app_eq (htoFun_comp f) (fiberSimplexOfConst p 1 (X.map ι.op x) hι1)
      change (toFun f).app (op ⦋m⦌) (fiberSimplexOfConst p 1 (X.map ι.op x) hι1) ≫
        BimoduleCollage.inr (termPresheaf ptCat.{u} B) =
        f.1.app (op ⦋m⦌) ((pullback.fst p v₁).app (op ⦋m⦌)
          (fiberSimplexOfConst p 1 (X.map ι.op x) hι1)) at hcomp
      rw [fiberSimplexOfConst_fst] at hcomp
      exact hcomp.trans (sset_naturality_apply f.1 ι.op x)
    · refine EnrichedFunctor.ext _ (fun t ↦ (h1 ⟨t.val.as.down, t.property⟩).elim)
        (fun t _ ↦ (h1 ⟨t.val.as.down, t.property⟩).elim)
  · intro g
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    apply inr_comp_injective (termPresheaf ptCat.{u} B)
    have hcomp := sset_comp_app_eq (htoFun_comp (invFun g)) z
    rw [simplicialNerveFunctor_map_app] at hcomp
    refine hcomp.trans ?_
    let x := (pullback.fst p v₁).app d z
    have hx1 : ∀ i : Fin (d.unop.len + 1),
        ((SSet.stdSimplex.isoNerve.{u} 1).hom.app d (p.app d (X.map (𝟙 d.unop).op x))).obj i =
          ULift.up 1 := fun i ↦ by
      rw [op_id, sset_map_id_apply, pullback_app_eq z]
      change (((v₁ ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom).app d _).obj i) = _
      rw [SSet.const_comp]; rfl
    have hres := hmk_restrict g d x d.unop.len (𝟙 d.unop) hx1
    rw [cosimplicialThickening.map_id, Category.id_comp] at hres
    refine hres.trans ?_
    congr 2
    apply fiberSimplex_ext
    rw [fiberSimplexOfConst_fst, op_id, sset_map_id_apply]

/-- Canonical isomorphism `C[X₀] ≅ C[X]₀` for any simplicial set `p : X ⟶ Δ[1]`. -/
theorem rightConeNerveEquiv_comp_inl {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u}))
    (A : SmallSimplicialCategory.{u})
    (f : { f : X ⟶ simplicialNerveFunctor.obj (rightCone A) //
      f ≫ BimoduleCollage.nerveProj (termPresheaf A ptCat.{u}) = p }) :
    rightConeNerveEquiv p A f ≫
        simplicialNerveFunctor.map (BimoduleCollage.inl (termPresheaf A ptCat.{u})) =
      pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ f.1 := by
  change (pullback.lift _ _ _ ≫ (BimoduleCollage.fiberZeroIso (termPresheaf A ptCat.{u})).inv) ≫ _ = _
  rw [← BimoduleCollage.fiberZeroIso_hom_fst, Category.assoc, Iso.inv_hom_id_assoc,
    pullback.lift_fst]

theorem leftConeNerveEquiv_comp_inr {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u}))
    (B : SmallSimplicialCategory.{u})
    (f : { f : X ⟶ simplicialNerveFunctor.obj (leftCone B) //
      f ≫ BimoduleCollage.nerveProj (termPresheaf ptCat.{u} B) = p }) :
    leftConeNerveEquiv p B f ≫
        simplicialNerveFunctor.map (BimoduleCollage.inr (termPresheaf ptCat.{u} B)) =
      pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ f.1 := by
  change (pullback.lift _ _ _ ≫ (BimoduleCollage.fiberOneIso (termPresheaf ptCat.{u} B)).inv) ≫ _ = _
  rw [← BimoduleCollage.fiberOneIso_hom_fst, Category.assoc, Iso.inv_hom_id_assoc,
    pullback.lift_fst]

def realizeFiberZeroHom {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u})) :
    coherentRealization.obj (correspondenceFiber p 0) ⟶ fiberCat (overInterval p) 0 where
  obj x := ⟨(coherentRealization.map
      (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))).obj x, by
    let v₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
    have hpb : pullback.fst p v₀ ≫ p =
        stdSimplex.isTerminalObj₀.from (correspondenceFiber p 0) ≫ v₀ :=
      (pullback.condition (f := p) (g := v₀)).trans
        (congrArg (· ≫ v₀) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    have hc : coherentRealization.map (pullback.fst p v₀) ≫ overInterval p =
        overInterval (stdSimplex.isTerminalObj₀.from (correspondenceFiber p 0) ≫ v₀) := by
      rw [overInterval_comp, hpb]
    have hx := congrArg (fun F : coherentRealization.obj (correspondenceFiber p 0) ⟶
      intervalCat.{u} ↦ (F.obj x).down) hc
    exact hx.trans (overInterval_const_obj 0 x)⟩
  map x y := (coherentRealization.map
    (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))).map x y
  map_id x := (coherentRealization.map
    (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))).map_id x
  map_comp x y z := (coherentRealization.map
    (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))).map_comp x y z

theorem realizeFiberZeroHom_incl {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u})) :
    realizeFiberZeroHom p ≫ fiberIncl (overInterval p) 0 =
      coherentRealization.map
        (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
    change (_ ≫ 𝟙 _) ≫ 𝟙 _ = _; simp only [Category.comp_id]; rfl)

def realizeFiberZeroIso {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u})) :
    coherentRealization.obj (correspondenceFiber p 0) ≅ fiberCat (overInterval p) 0 := by
  let M₀ := correspondenceFiber p 0
  let E₀ := fiberCat (overInterval p) 0
  let v₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let ι : M₀ ⟶ X := pullback.fst p v₀
  let to₀ : coherentRealization.obj M₀ ⟶ E₀ := realizeFiberZeroHom p
  let adjEquiv (A : SmallSimplicialCategory.{u}) :
      { F : coherentRealization.obj X ⟶ rightCone A // F ≫ BimoduleCollage.proj _ = overInterval p } ≃
      { f : X ⟶ simplicialNerveFunctor.obj (rightCone A) // f ≫ BimoduleCollage.nerveProj _ = p } :=
    { toFun := fun F ↦ ⟨coherentRealizationAdjunction.homEquiv X _ F.1,
        (comp_eq_overInterval_iff p _ F.1).1 F.2⟩
      invFun := fun f ↦ ⟨(coherentRealizationAdjunction.homEquiv X _).symm f.1,
        (comp_eq_overInterval_iff p _ _).2 (by simpa only [Equiv.apply_symm_apply] using f.2)⟩
      left_inv := fun F ↦ Subtype.ext (Equiv.symm_apply_apply _ _)
      right_inv := fun f ↦ Subtype.ext (Equiv.apply_symm_apply _ _) }
  let yonedaEquiv (A : SmallSimplicialCategory.{u}) :
      (E₀ ⟶ A) ≃ (coherentRealization.obj M₀ ⟶ A) :=
    (rightConeHomEquiv (overInterval p) A).symm.trans
      ((adjEquiv A).trans ((rightConeNerveEquiv p A).trans
        (coherentRealizationAdjunction.homEquiv M₀ A).symm))
  have hyoneda_eq (A : SmallSimplicialCategory.{u}) (g : E₀ ⟶ A) :
      yonedaEquiv A g = to₀ ≫ g := by
    apply (coherentRealizationAdjunction.homEquiv M₀ A).injective
    dsimp only [yonedaEquiv, Equiv.trans_apply]
    rw [Equiv.apply_symm_apply]
    have : Mono v₀ := mono_const_vertex 0
    have hMono : Mono (simplicialNerveFunctor.map (BimoduleCollage.inl (termPresheaf A ptCat.{u}))) := by
      rw [← BimoduleCollage.fiberZeroIso_hom_fst]
      have : Mono (pullback.fst (BimoduleCollage.nerveProj (termPresheaf A ptCat.{u})) v₀) :=
        pullback.fst_of_mono
      exact mono_comp _ _
    apply (cancel_mono (simplicialNerveFunctor.map (BimoduleCollage.inl (termPresheaf A ptCat.{u})))).1
    have hL : rightConeNerveEquiv p A (adjEquiv A ((rightConeHomEquiv (overInterval p) A).symm g)) ≫
        simplicialNerveFunctor.map (BimoduleCollage.inl (termPresheaf A ptCat.{u})) =
        ι ≫ coherentRealizationAdjunction.homEquiv X _ (rightConeExtend (overInterval p) g) :=
      rightConeNerveEquiv_comp_inl p A _
    rw [hL, ← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
    congr 1
    rw [← realizeFiberZeroHom_incl, Category.assoc]
    exact congrArg (to₀ ≫ ·) (fiberIncl_comp_rightConeExtend (overInterval p) g)
  let inv₀ : E₀ ⟶ coherentRealization.obj M₀ := (yonedaEquiv (coherentRealization.obj M₀)).symm (𝟙 _)
  refine
    { hom := to₀
      inv := inv₀
      hom_inv_id := (hyoneda_eq _ inv₀).symm.trans (Equiv.apply_symm_apply _ _)
      inv_hom_id := (yonedaEquiv E₀).injective (by
        rw [hyoneda_eq, hyoneda_eq, ← Category.assoc,
          (hyoneda_eq _ inv₀).symm.trans (Equiv.apply_symm_apply _ _),
          Category.id_comp, Category.comp_id]) }

/-- Canonical isomorphism `C[X₁] ≅ C[X]₁` for any simplicial set `p : X ⟶ Δ[1]`. -/
def realizeFiberOneHom {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u})) :
    coherentRealization.obj (correspondenceFiber p 1) ⟶ fiberCat (overInterval p) 1 where
  obj x := ⟨(coherentRealization.map
      (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))).obj x, by
    let v₁ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)
    have hpb : pullback.fst p v₁ ≫ p =
        stdSimplex.isTerminalObj₀.from (correspondenceFiber p 1) ≫ v₁ :=
      (pullback.condition (f := p) (g := v₁)).trans
        (congrArg (· ≫ v₁) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    have hc : coherentRealization.map (pullback.fst p v₁) ≫ overInterval p =
        overInterval (stdSimplex.isTerminalObj₀.from (correspondenceFiber p 1) ≫ v₁) := by
      rw [overInterval_comp, hpb]
    have hx := congrArg (fun F : coherentRealization.obj (correspondenceFiber p 1) ⟶
      intervalCat.{u} ↦ (F.obj x).down) hc
    exact hx.trans (overInterval_const_obj 1 x)⟩
  map x y := (coherentRealization.map
    (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))).map x y
  map_id x := (coherentRealization.map
    (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))).map_id x
  map_comp x y z := (coherentRealization.map
    (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))).map_comp x y z

theorem realizeFiberOneHom_incl {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u})) :
    realizeFiberOneHom p ≫ fiberIncl (overInterval p) 1 =
      coherentRealization.map
        (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
    change (_ ≫ 𝟙 _) ≫ 𝟙 _ = _; simp only [Category.comp_id]; rfl)

def realizeFiberOneIso {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u})) :
    coherentRealization.obj (correspondenceFiber p 1) ≅ fiberCat (overInterval p) 1 := by
  let M₁ := correspondenceFiber p 1
  let E₁ := fiberCat (overInterval p) 1
  let v₁ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  let ι : M₁ ⟶ X := pullback.fst p v₁
  let to₁ : coherentRealization.obj M₁ ⟶ E₁ := realizeFiberOneHom p
  let adjEquiv (B : SmallSimplicialCategory.{u}) :
      { F : coherentRealization.obj X ⟶ leftCone B // F ≫ BimoduleCollage.proj _ = overInterval p } ≃
      { f : X ⟶ simplicialNerveFunctor.obj (leftCone B) // f ≫ BimoduleCollage.nerveProj _ = p } :=
    { toFun := fun F ↦ ⟨coherentRealizationAdjunction.homEquiv X _ F.1,
        (comp_eq_overInterval_iff p _ F.1).1 F.2⟩
      invFun := fun f ↦ ⟨(coherentRealizationAdjunction.homEquiv X _).symm f.1,
        (comp_eq_overInterval_iff p _ _).2 (by simpa only [Equiv.apply_symm_apply] using f.2)⟩
      left_inv := fun F ↦ Subtype.ext (Equiv.symm_apply_apply _ _)
      right_inv := fun f ↦ Subtype.ext (Equiv.apply_symm_apply _ _) }
  let yonedaEquiv (B : SmallSimplicialCategory.{u}) :
      (E₁ ⟶ B) ≃ (coherentRealization.obj M₁ ⟶ B) :=
    (leftConeHomEquiv (overInterval p) B).symm.trans
      ((adjEquiv B).trans ((leftConeNerveEquiv p B).trans
        (coherentRealizationAdjunction.homEquiv M₁ B).symm))
  have hyoneda_eq (B : SmallSimplicialCategory.{u}) (g : E₁ ⟶ B) :
      yonedaEquiv B g = to₁ ≫ g := by
    apply (coherentRealizationAdjunction.homEquiv M₁ B).injective
    dsimp only [yonedaEquiv, Equiv.trans_apply]
    rw [Equiv.apply_symm_apply]
    have : Mono v₁ := mono_const_vertex 1
    have hMono : Mono (simplicialNerveFunctor.map (BimoduleCollage.inr (termPresheaf ptCat.{u} B))) := by
      rw [← BimoduleCollage.fiberOneIso_hom_fst]
      have : Mono (pullback.fst (BimoduleCollage.nerveProj (termPresheaf ptCat.{u} B)) v₁) :=
        pullback.fst_of_mono
      exact mono_comp _ _
    apply (cancel_mono (simplicialNerveFunctor.map (BimoduleCollage.inr (termPresheaf ptCat.{u} B)))).1
    have hL : leftConeNerveEquiv p B (adjEquiv B ((leftConeHomEquiv (overInterval p) B).symm g)) ≫
        simplicialNerveFunctor.map (BimoduleCollage.inr (termPresheaf ptCat.{u} B)) =
        ι ≫ coherentRealizationAdjunction.homEquiv X _ (leftConeExtend (overInterval p) g) :=
      leftConeNerveEquiv_comp_inr p B _
    rw [hL, ← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
    congr 1
    rw [← realizeFiberOneHom_incl, Category.assoc]
    exact congrArg (to₁ ≫ ·) (fiberIncl_comp_leftConeExtend (overInterval p) g)
  let inv₁ : E₁ ⟶ coherentRealization.obj M₁ := (yonedaEquiv (coherentRealization.obj M₁)).symm (𝟙 _)
  refine
    { hom := to₁
      inv := inv₁
      hom_inv_id := (hyoneda_eq _ inv₁).symm.trans (Equiv.apply_symm_apply _ _)
      inv_hom_id := (yonedaEquiv E₁).injective (by
        rw [hyoneda_eq, hyoneda_eq, ← Category.assoc,
          (hyoneda_eq _ inv₁).symm.trans (Equiv.apply_symm_apply _ _),
          Category.id_comp, Category.comp_id]) }

/-! ### Functorial Kan replacement of small simplicial categories over `[1]` -/

/-- Functorial locally-Kan replacement `Sing(|-|)` on hom simplicial sets. -/
abbrev kanCatObj (C : SmallSimplicialCategory.{u}) : SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} (singularEnrichment (cgRealizationEnrichment C))

abbrev kanCatMap {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D) :
    kanCatObj C ⟶ kanCatObj D :=
  enrichedFunctorTransport (C := cgRealizationEnrichment C) (D := cgRealizationEnrichment D)
    cgSingular (cgRealizationEnrichedFunctor (C := C) (D := D) F)

abbrev kanCatUnit (C : SmallSimplicialCategory.{u}) : C ⟶ kanCatObj C :=
  cgEnrichmentUnit C

open scoped SSet.modelCategoryQuillen in
theorem kanCatObj_locallyKan (C : SmallSimplicialCategory.{u}) (x y : kanCatObj C) :
    (x ⟶[SSet.{u}] y).KanComplex := by
  let X := cgGeometricRealization.obj ((show C from x) ⟶[SSet.{u}] y)
  let e := cgSingularIso.app X
  have hFibration : Fibration e.hom := (fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  exact @isFibrant_of_fibration _ _ _ _ _ _ _ e.hom hFibration
    (singularSet_kanComplex (cgForgetToTop.obj X))

theorem kanCatMap_isGeometricEquivalence {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    (hF : SimplicialFunctor.IsGeometricEquivalence F) :
    SimplicialFunctor.IsGeometricEquivalence (kanCatMap F) := by
  have h1 := SimplicialFunctor.precomp_geometricEquivalence_iff (kanCatUnit C) (kanCatMap F)
    (cgEnrichmentUnit_isGeometricEquivalence C)
  have h2 := SimplicialFunctor.postcomp_geometricEquivalence_iff F (kanCatUnit D)
    (cgEnrichmentUnit_isGeometricEquivalence D)
  have hnat : (kanCatUnit C).comp SSet.{u} (kanCatMap F) = F.comp SSet.{u} (kanCatUnit D) :=
    cgEnrichmentUnit_naturality F
  rw [hnat] at h1
  rw [SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff] at hF ⊢
  exact ⟨h1.1.1 (h2.1.2 hF.1), h1.2.1 (h2.2.2 hF.2)⟩

theorem empty_kanReplacement {X : SSet.{u}} (hX : ∀ d, IsEmpty (X.obj d))
    (d : SimplexCategoryᵒᵖ) :
    IsEmpty ((cgSingular.obj (cgGeometricRealization.obj X)).obj d) := by
  refine ⟨fun σ ↦ ?_⟩
  let emptyCG : CompactlyGeneratedWeakHausdorff.{u} :=
    TopologicalCategory.discreteSpace PEmpty.{u + 1}
  have hI : IsInitial X :=
    IsInitial.ofUniqueHom
      (fun Y ↦
        { app := fun s ↦ ↾fun x ↦ (hX s).elim x
          naturality := fun _ _ _ ↦ by
            apply ConcreteCategory.hom_ext; intro x; exact (hX _).elim x })
      (fun Y m ↦ by
        apply NatTrans.ext; funext s; apply ConcreteCategory.hom_ext; intro x
        exact (hX s).elim x)
  let f : cgGeometricRealization.obj X ⟶ emptyCG :=
    (cgGeometricRealizationAdjunction.homEquiv X emptyCG).symm (hI.to _)
  let σEmpty := (cgSingularIso.app emptyCG).hom.app d ((cgSingular.map f).app d σ)
  exact (TopCat.toSSetObjEquiv (cgForgetToTop.obj emptyCG) d σEmpty
    (Convexity.StdSimplex.single 0)).elim

/-- A projection `q : E ⟶ [1]` lifts strictly to `kanCatObj E ⟶ [1]`. -/
def kanOverInterval {E : SmallSimplicialCategory.{u}} (q : E ⟶ intervalCat.{u}) :
    kanCatObj E ⟶ intervalCat.{u} where
  obj x := q.obj x
  map x y :=
    if h : (q.obj x).down ≤ (q.obj y).down then
      { app := fun _ ↦ ↾fun _ ↦
          show (show ULift.{u} (Fin 2) from q.obj x) ⟶ (show ULift.{u} (Fin 2) from q.obj y) from
            homOfLE (show (show ULift.{u} (Fin 2) from q.obj x) ≤ q.obj y from h)
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro _
          exact (BimoduleCollage.intervalHom_subsingleton _ _ _).elim _ _ }
    else
      { app := fun d ↦ ↾fun f ↦
          have hx : (q.obj x).down = 1 := by
            have := (q.obj x).down.isLt; have := (q.obj y).down.isLt; omega
          have hy : (q.obj y).down = 0 := by
            have := (q.obj x).down.isLt; have := (q.obj y).down.isLt; omega
          (empty_kanReplacement (X := (show E from x) ⟶[SSet.{u}] y)
            (fun s ↦ ⟨fun g ↦ backwardHom_empty q hx hy g⟩) d).elim f
        naturality := fun d₁ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro f
          have hx : (q.obj x).down = 1 := by
            have := (q.obj x).down.isLt; have := (q.obj y).down.isLt; omega
          have hy : (q.obj y).down = 0 := by
            have := (q.obj x).down.isLt; have := (q.obj y).down.isLt; omega
          exact (empty_kanReplacement (X := (show E from x) ⟶[SSet.{u}] y)
            (fun s ↦ ⟨fun g ↦ backwardHom_empty q hx hy g⟩) d₁).elim f }
  map_id x := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _
    exact (BimoduleCollage.intervalHom_subsingleton _ _ d).elim _ _
  map_comp x y z := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _
    exact (BimoduleCollage.intervalHom_subsingleton _ _ d).elim _ _

theorem kanCatUnit_comp_kanOverInterval {E : SmallSimplicialCategory.{u}}
    (q : E ⟶ intervalCat.{u}) :
    kanCatUnit E ≫ kanOverInterval q = q := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _
  exact (BimoduleCollage.intervalHom_subsingleton _ _ d).elim _ _

theorem kanCatMap_comp_kanOverInterval {E₁ E₂ : SmallSimplicialCategory.{u}}
    {q₁ : E₁ ⟶ intervalCat.{u}} {q₂ : E₂ ⟶ intervalCat.{u}} (F : E₁ ⟶ E₂) (hF : F ≫ q₂ = q₁) :
    kanCatMap F ≫ kanOverInterval q₂ = kanOverInterval q₁ := by
  refine EnrichedFunctor.ext _ (fun x ↦ by
    change q₂.obj (F.obj x) = q₁.obj x
    exact congrArg (fun k : E₁ ⟶ intervalCat.{u} ↦ k.obj x) hF)
    (fun x y ↦ ?_)
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _
  exact (BimoduleCollage.intervalHom_subsingleton _ _ d).elim _ _

/-- The `k`-fiber of `kanOverInterval q` is literally `kanCatObj (fiberCat q k)`. -/
def kanFiberIso {E : SmallSimplicialCategory.{u}} (q : E ⟶ intervalCat.{u}) (k : Fin 2) :
    fiberCat (kanOverInterval q) k ≅ kanCatObj (fiberCat q k) where
  hom :=
    { obj := id
      map := fun _ _ ↦ 𝟙 _
      map_id := fun _ ↦ Category.comp_id _
      map_comp := fun _ _ _ ↦ by
        change eComp SSet.{u} _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} _ _ _
        rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp] }
  inv :=
    { obj := id
      map := fun _ _ ↦ 𝟙 _
      map_id := fun _ ↦ Category.comp_id _
      map_comp := fun _ _ _ ↦ by
        change eComp SSet.{u} _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} _ _ _
        rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp] }
  hom_inv_id := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
    change (𝟙 _ ≫ 𝟙 _) ≫ eqToHom _ = 𝟙 _; simp only [eqToHom_refl, Category.comp_id])
  inv_hom_id := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
    change (𝟙 _ ≫ 𝟙 _) ≫ eqToHom _ = 𝟙 _; simp only [eqToHom_refl, Category.comp_id])

end RealizeFibersAndKan


end
end HigherToposTheory.InftyCorrespondencesInternal
end
