module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedPresentations
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.EnrichedReflexiveCoequalizers HigherToposTheory.EnrichedModel.EnrichedPresentations

namespace HigherToposTheory.EnrichedModel.EnrichedFreePaths

set_option backward.isDefEq.respectTransparency false

noncomputable section
universe w u

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] {X : Type w}
  (G : Graph V X)

inductive Path : X → X → Type w
  | nil (x : X) : Path x x
  | cons (e : G.Edge) {y : X} : Path (G.tgt e) y → Path (G.src e) y

variable {G}

@[simp] def word : {x y : X} → Path G x y → V
  | _, _, .nil _ => 𝟙_ V
  | _, _, .cons e p => G.label e ⊗ word p

variable [HasCoproducts.{w} V]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)]

abbrev hom (x y : X) : V := ∐ (word : Path G x y → V)

abbrev ι {x y : X} (p : Path G x y) : word p ⟶ hom (G := G) x y := Sigma.ι word p

def leftColimit (L : V) (x y : X) :
    IsColimit (Cofan.mk (L ⊗ hom (G := G) x y) fun p => L ◁ ι p :
      Cofan (fun p : Path G x y => L ⊗ word p)) :=
  isColimitOfHasCoproductOfPreservesColimit (tensorLeft L) word

def rightColimit (x y : X) (R : V) :
    IsColimit (Cofan.mk (hom (G := G) x y ⊗ R) fun p => ι p ▷ R :
      Cofan (fun p : Path G x y => word p ⊗ R)) :=
  isColimitOfHasCoproductOfPreservesColimit (tensorRight R) word

def prepend (e : G.Edge) (y : X) : G.label e ⊗ hom (G := G) (G.tgt e) y ⟶ hom (G := G) (G.src e) y :=
  (leftColimit (G.label e) (G.tgt e) y).desc (Cofan.mk _ fun p => ι (.cons e p))

omit [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)] in
@[reassoc] theorem prepend_ι (e : G.Edge) {y : X} (p : Path G (G.tgt e) y) :
    (G.label e ◁ ι p) ≫ prepend e y = ι (.cons e p) :=
  (leftColimit (G.label e) (G.tgt e) y).fac (Cofan.mk _ fun q => ι (.cons e q)) ⟨p⟩

variable (G) in
abbrev unit (x : X) : 𝟙_ V ⟶ hom (G := G) x x := ι (.nil (G := G) x)

def wordComp : ∀ {x y z : X} (p : Path G x y), word p ⊗ hom (G := G) y z ⟶ hom (G := G) x z
  | _, _, _, .nil _ => (λ_ _).hom
  | _, _, z, .cons e p => (α_ _ _ _).hom ≫ G.label e ◁ wordComp p ≫ prepend e z

def comp (x y z : X) : hom (G := G) x y ⊗ hom (G := G) y z ⟶ hom (G := G) x z :=
  (rightColimit x y (hom (G := G) y z)).desc (Cofan.mk _ fun p => wordComp p)

@[reassoc] theorem comp_ι {x y z : X} (p : Path G x y) :
    (ι p ▷ hom (G := G) y z) ≫ comp x y z = wordComp p :=
  (rightColimit x y (hom (G := G) y z)).fac (Cofan.mk _ fun p => wordComp p) ⟨p⟩

omit [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)] in
theorem hom_ext {x y : X} {Z : V} {a b : hom (G := G) x y ⟶ Z}
    (h : ∀ p : Path G x y, ι p ≫ a = ι p ≫ b) : a = b :=
  (coproductIsCoproduct word).hom_ext (fun ⟨p⟩ => h p)

omit [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)] in
theorem right_ext {x y : X} {R Z : V} {a b : hom (G := G) x y ⊗ R ⟶ Z}
    (h : ∀ p : Path G x y, (ι p ▷ R) ≫ a = (ι p ▷ R) ≫ b) : a = b :=
  (rightColimit x y R).hom_ext (fun ⟨p⟩ => h p)

omit [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)] in
theorem left_ext {y z : X} {L Z : V} {a b : L ⊗ hom (G := G) y z ⟶ Z}
    (h : ∀ p : Path G y z, (L ◁ ι p) ≫ a = (L ◁ ι p) ≫ b) : a = b :=
  (leftColimit L y z).hom_ext (fun ⟨p⟩ => h p)

omit [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)] in
theorem wordComp_unit {x y : X} (p : Path G x y) :
    (word p ◁ unit G y) ≫ wordComp (z := y) p = (ρ_ (word p)).hom ≫ ι p := by
  induction p with
  | nil x =>
    change ((𝟙_ V) ◁ unit G x) ≫ (λ_ _).hom = (ρ_ (𝟙_ V)).hom ≫ unit G x
    rw [leftUnitor_naturality, unitors_equal]
  | @cons e y p ih =>
    change ((G.label e ⊗ word p) ◁ unit G y) ≫
      (α_ _ _ _).hom ≫ G.label e ◁ wordComp p ≫ prepend e y =
      (ρ_ (G.label e ⊗ word p)).hom ≫ ι (.cons e p)
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, ih,
      whiskerLeft_comp, Category.assoc, prepend_ι, rightUnitor_tensor_hom]
    erw [Category.assoc]

@[reassoc] theorem prepend_comp (e : G.Edge) (y z : X) :
    prepend e y ▷ hom (G := G) y z ≫ comp (G.src e) y z =
      (α_ _ _ _).hom ≫ G.label e ◁ comp (G.tgt e) y z ≫ prepend e z := by
  let L := G.label e
  let R := hom (G := G) y z
  let lc := leftColimit (G := G) L (G.tgt e) y
  let tc := isColimitCofanMkObjOfIsColimit (tensorRight R) _ _ lc
  apply tc.hom_ext
  rintro ⟨p⟩
  change (L ◁ ι p) ▷ R ≫ _ = (L ◁ ι p) ▷ R ≫ _
  rw [← comp_whiskerRight_assoc, prepend_ι, comp_ι, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, comp_ι]
  rfl

theorem wordComp_assoc {v x y z : X} (p : Path G v x) :
    (α_ (word p) (hom (G := G) x y) (hom (G := G) y z)).inv ≫
      wordComp (z := y) p ▷ hom (G := G) y z ≫ comp v y z =
    word p ◁ comp x y z ≫ wordComp p := by
  induction p with
  | nil x =>
    change (α_ (𝟙_ V) _ _).inv ≫ (λ_ _).hom ▷ _ ≫ comp x y z =
      (𝟙_ V) ◁ comp x y z ≫ (λ_ _).hom
    rw [leftUnitor_naturality, ← leftUnitor_tensor_hom_assoc]
  | @cons e x p ih =>
    let L := G.label e
    let M := word p
    let N := hom (G := G) x y
    let O := hom (G := G) y z
    let W := wordComp (z := y) p
    change (α_ (L ⊗ M) N O).inv ≫
      ((α_ L M N).hom ≫ L ◁ W ≫ prepend e y) ▷ O ≫ comp (G.src e) y z =
      (L ⊗ M) ◁ comp x y z ≫ (α_ L M _).hom ≫
        L ◁ wordComp p ≫ prepend e z
    simp only [comp_whiskerRight, Category.assoc]
    erw [prepend_comp e y z, associator_naturality_middle_assoc,
      associator_naturality_right_assoc]
    erw [pentagon_inv_hom_hom_hom_inv_assoc]
    dsimp only [L, M, N, O, W]
    simp only [← whiskerLeft_comp_assoc, ih]

@[instance_reducible] def enrichment : EnrichedCategory V X where
  Hom := hom (G := G)
  id := unit G
  comp := comp
  id_comp x y := by
    rw [comp_ι (Path.nil x)]
    exact Iso.inv_hom_id _
  comp_id x y := by
    apply hom_ext
    intro p
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      comp_ι, wordComp_unit, Iso.inv_hom_id_assoc, Category.comp_id]
  assoc v x y z := by
    apply right_ext
    intro p
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, comp_ι,
      ← whisker_exchange_assoc, comp_ι, wordComp_assoc]

variable {Y : Type w} {E : EnrichedCategory V Y} {k : X → Y} (a : G.Map E k)

def eval : ∀ {x y : X} (p : Path G x y), word p ⟶ E.Hom (k x) (k y)
  | _, _, .nil x => E.id (k x)
  | _, y, .cons e p =>
    (a e ⊗ₘ eval p) ≫ E.comp (k (G.src e)) (k (G.tgt e)) (k y)

abbrev extendMap (x y : X) : hom (G := G) x y ⟶ E.Hom (k x) (k y) :=
  Sigma.desc (fun p : Path G x y => eval a p)

omit [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)] in
@[reassoc] theorem extend_ι {x y : X} (p : Path G x y) :
    ι p ≫ extendMap a x y = eval a p :=
  Sigma.ι_comp_desc _ _

omit [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)] in
@[reassoc] theorem extend_prepend (e : G.Edge) (y : X) :
    prepend e y ≫ extendMap a (G.src e) y =
      (a e ⊗ₘ extendMap a (G.tgt e) y) ≫ E.comp (k (G.src e)) (k (G.tgt e)) (k y) := by
  apply left_ext
  intro p
  rw [prepend_ι_assoc, extend_ι, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, extend_ι]
  rfl

attribute [reassoc] EnrichedCategory.id_comp EnrichedCategory.comp_id EnrichedCategory.assoc

omit [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)] in
theorem extend_wordComp {x y z : X} (p : Path G x y) :
    wordComp (z := z) p ≫ extendMap a x z =
      (eval a p ⊗ₘ extendMap a y z) ≫ E.comp (k x) (k y) (k z) := by
  induction p with
  | nil x =>
    change (λ_ _).hom ≫ extendMap a x z =
      (E.id (k x) ⊗ₘ extendMap a x z) ≫ E.comp (k x) (k x) (k z)
    have h := E.id_comp (k x) (k z)
    rw [Iso.inv_comp_eq] at h
    rw [Category.comp_id] at h
    rw [← leftUnitor_naturality, ← h, ← Category.assoc, ← tensorHom_id, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  | @cons e y p ih =>
    simp only [wordComp, eval, Category.assoc]
    let L := G.label e
    let t := extendMap a y z
    let m := E.comp (k (G.src e)) (k (G.tgt e)) (k y)
    let n := E.comp (k (G.tgt e)) (k y) (k z)
    change (α_ L _ _).hom ≫ L ◁ wordComp p ≫ prepend e z ≫ extendMap a (G.src e) z =
      (((a e ⊗ₘ eval a p) ≫ m) ⊗ₘ t) ≫ E.comp (k (G.src e)) (k y) (k z)
    rw [extend_prepend, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, ih]
    rw [show (a e ⊗ₘ ((eval a p ⊗ₘ t) ≫ n)) =
        (a e ⊗ₘ (eval a p ⊗ₘ t)) ≫ E.Hom (k (G.src e)) (k (G.tgt e)) ◁ n by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]]
    rw [Category.assoc, ← E.assoc, associator_inv_naturality_assoc, Iso.hom_inv_id_assoc]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]

def extend : Over (enrichment (G := G)) E k where
  map := extendMap a
  id x := extend_ι a (.nil x)
  comp x y z := by
    apply right_ext
    intro p
    change (ι p ▷ _) ≫ comp x y z ≫ extendMap a x z =
      (ι p ▷ _) ≫ (extendMap a x y ⊗ₘ extendMap a y z) ≫ E.comp (k x) (k y) (k z)
    rw [comp_ι_assoc, extend_wordComp, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, extend_ι]

def edge (e : G.Edge) : G.label e ⟶ hom (G := G) (G.src e) (G.tgt e) :=
  (ρ_ (G.label e)).inv ≫ ι (.cons e (.nil (G.tgt e)))

omit [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)] in
theorem extend_edge (e : G.Edge) :
    edge e ≫ extendMap a (G.src e) (G.tgt e) = a e := by
  erw [edge, Category.assoc, extend_ι]
  change (ρ_ (G.label e)).inv ≫ (a e ⊗ₘ E.id (k (G.tgt e))) ≫
    E.comp (k (G.src e)) (k (G.tgt e)) (k (G.tgt e)) = a e
  rw [tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc, E.comp_id, Category.comp_id]

@[reassoc] theorem edge_comp (e : G.Edge) (y : X) :
    edge e ▷ hom (G := G) (G.tgt e) y ≫ comp (G.src e) (G.tgt e) y = prepend e y := by
  erw [edge, comp_whiskerRight_assoc, comp_ι]
  change (ρ_ (G.label e)).inv ▷ _ ≫ (α_ _ _ _).hom ≫
    G.label e ◁ (λ_ _).hom ≫ prepend e y = prepend e y
  rw [triangle_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

theorem edge_ext {H K : Over (enrichment (G := G)) E k}
    (h : ∀ e : G.Edge, edge e ≫ H.map (G.src e) (G.tgt e) =
      edge e ≫ K.map (G.src e) (G.tgt e)) : H = K := by
  have he (L : Over (enrichment (G := G)) E k) {y : X} (e : G.Edge)
      (p : Path G (G.tgt e) y) :
      ι (.cons e p) ≫ L.map (G.src e) y =
        ((edge e ≫ L.map (G.src e) (G.tgt e)) ⊗ₘ (ι p ≫ L.map (G.tgt e) y)) ≫
          E.comp (k (G.src e)) (k (G.tgt e)) (k y) := by
    erw [← prepend_ι, Category.assoc, ← edge_comp, ← Category.assoc,
      ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, Category.comp_id]
    erw [Category.assoc]
    change (edge e ⊗ₘ ι p) ≫ (enrichment (G := G)).comp _ _ _ ≫ L.map _ _ = _
    rw [L.comp, tensorHom_comp_tensorHom_assoc]
  have agreement {x y : X} (p : Path G x y) : ι p ≫ H.map x y = ι p ≫ K.map x y := by
    induction p with
    | nil x => exact (H.id x).trans (K.id x).symm
    | cons e p ih => rw [he H, he K, h e, ih]
  cases H
  cases K
  congr
  funext x y
  exact hom_ext agreement

variable (G) in
def free : Free G where
  enr := enrichment
  edge := edge
  extend := extend
  extend_edge := extend_edge
  hom_ext := edge_ext

end

end HigherToposTheory.EnrichedModel.EnrichedFreePaths
