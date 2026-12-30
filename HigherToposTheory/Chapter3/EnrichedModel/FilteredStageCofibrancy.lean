module

public import HigherToposTheory.Chapter3.EnrichedModel.FilteredCofibrantResolution

/-!
# Cofibrant filtered enriched categories have projectively cofibrant stages

[HTT Lemma A.3.5.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=912), April 2017,
printed p. 894.

For a diagram `X : A ⥤ EnrichedCat_V`, the Grothendieck construction `Groth(X)` of HTT
Definition A.3.5.11 is `A`-filtered, and functors `D ⟶ Groth(X)` from an `A`-filtered enriched
category `D` that preserve the rank correspond to maps from the diagram of stages
`a ↦ D≤a` to `X`. We use the following pieces of this correspondence.

* `grothMap φ : Groth(X) ⟶ Groth(Y)` for a map of diagrams `φ : X ⟶ Y`. If `φ` is a pointwise
  trivial fibration, then so is `grothMap φ` (`trivialFibrations_grothMap`).
* The unit `grothUnit FD : D ⟶ Groth(a ↦ D≤a)`, `d ↦ (r d, d)`.
* `stageNat G` : the map of diagrams of stages induced by a rank-preserving functor `G`, and
  `grothProjNat X : (a ↦ Groth(X)≤a) ⟶ X`, given by the functors `π_a`.

A lifting problem of the diagram of stages of `D` against a pointwise trivial fibration
`p : X ⟶ Y` becomes a lifting problem of `D` against `grothMap p`, which is solved when `D` is
cofibrant. This proves `StageCofibrancy`, and with it HTT Lemma A.3.5.9
(`cofibrantResolutionsExist`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

open GrothendieckCore

namespace GrothendieckCore

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

theorem functor_comp_assoc {X₀ X₁ X₂ X₃ : Type w} [EnrichedCategory V X₀]
    [EnrichedCategory V X₁] [EnrichedCategory V X₂] [EnrichedCategory V X₃]
    (F : EnrichedFunctor V X₀ X₁) (G : EnrichedFunctor V X₁ X₂) (H : EnrichedFunctor V X₂ X₃) :
    (F.comp V G).comp V H = F.comp V (G.comp V H) :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun _ _ ↦ (Category.comp_id _).trans (Category.assoc _ _ _)

/-- `idCore` is natural with respect to a functor commuting with the identities. -/
theorem idCore_mapCore_nat {X Y : Type w} [EnrichedCategory V X] [EnrichedCategory V Y]
    {I : EnrichedFunctor V X X} {I' : EnrichedFunctor V Y Y} {K : EnrichedFunctor V X Y}
    (e₀ : EnrichedFunctor.id V X = I) (e₀' : EnrichedFunctor.id V Y = I')
    (n : I.comp V K = K.comp V I') (c : X) :
    idCore e₀ c ≫ mapCore n c c = idCore e₀' (K.obj c) := by
  subst e₀ e₀'
  rw [idCore_rfl, idCore_rfl, mapCore_eq]
  erw [eqToHom_refl, Category.comp_id]
  exact K.map_id c

/-- `compCore` is natural with respect to functors commuting with the transition functors. -/
theorem compCore_mapCore_nat {X₀ X₁ X₂ Y₀ Y₁ Y₂ : Type w} [EnrichedCategory V X₀]
    [EnrichedCategory V X₁] [EnrichedCategory V X₂] [EnrichedCategory V Y₀]
    [EnrichedCategory V Y₁] [EnrichedCategory V Y₂]
    {F₀₁ : EnrichedFunctor V X₀ X₁} {F₁₂ : EnrichedFunctor V X₁ X₂}
    {F₀₂ : EnrichedFunctor V X₀ X₂} {G₀₁ : EnrichedFunctor V Y₀ Y₁}
    {G₁₂ : EnrichedFunctor V Y₁ Y₂} {G₀₂ : EnrichedFunctor V Y₀ Y₂}
    {K₀ : EnrichedFunctor V X₀ Y₀} {K₁ : EnrichedFunctor V X₁ Y₁} {K₂ : EnrichedFunctor V X₂ Y₂}
    (e : F₀₁.comp V F₁₂ = F₀₂) (e' : G₀₁.comp V G₁₂ = G₀₂)
    (n₀₁ : F₀₁.comp V K₁ = K₀.comp V G₀₁) (n₁₂ : F₁₂.comp V K₂ = K₁.comp V G₁₂)
    (n₀₂ : F₀₂.comp V K₂ = K₀.comp V G₀₂) (c : X₀) (d : X₁) (k : X₂) :
    compCore e c d k ≫ mapCore n₀₂ c k =
      (mapCore n₀₁ c d ⊗ₘ mapCore n₁₂ d k) ≫ compCore e' (K₀.obj c) (K₁.obj d) (K₂.obj k) := by
  subst e'
  have e₃ : F₀₁.comp V (K₁.comp V G₁₂) = K₀.comp V (G₀₁.comp V G₁₂) :=
    (functor_comp_assoc _ _ _).symm.trans ((congrArg (·.comp V G₁₂) n₀₁).trans
      (functor_comp_assoc _ _ _))
  rw [compCore_mapCore e n₀₂ e₃ n₁₂ c d k, compCore_rfl]
  have h := mapCore_comp e₃ n₀₁ rfl (functor_comp_assoc _ _ _) c d rfl
  erw [eqToHom_refl, Category.comp_id] at h
  rw [h]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ eComp V _ _ _) ?_
  rw [← tensorHom_id]
  symm
  exact (tensorHom_comp_tensorHom _ _ _ _).trans (congrArg (_ ⊗ₘ ·) (Category.comp_id _))

end GrothendieckCore


section Conj

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

theorem conj_nat {M₀₁ M₁₂ M₀₂ H₀₁ H₁₂ H₀₂ N₀₁ N₁₂ N₀₂ H'₀₁ H'₁₂ H'₀₂ : V}
    (e₀₁ : H₀₁ = M₀₁) (e₁₂ : H₁₂ = M₁₂) (e₀₂ : H₀₂ = M₀₂) (f₀₁ : H'₀₁ = N₀₁)
    (f₁₂ : H'₁₂ = N₁₂) (f₀₂ : H'₀₂ = N₀₂)
    (c : M₀₁ ⊗ M₁₂ ⟶ M₀₂) (c' : N₀₁ ⊗ N₁₂ ⟶ N₀₂) (m₀₁ : M₀₁ ⟶ N₀₁) (m₁₂ : M₁₂ ⟶ N₁₂)
    (m₀₂ : M₀₂ ⟶ N₀₂) (h : c ≫ m₀₂ = (m₀₁ ⊗ₘ m₁₂) ≫ c') :
    ((eqToHom e₀₁ ⊗ₘ eqToHom e₁₂) ≫ c ≫ eqToHom e₀₂.symm) ≫
        (eqToHom e₀₂ ≫ m₀₂ ≫ eqToHom f₀₂.symm) =
      ((eqToHom e₀₁ ≫ m₀₁ ≫ eqToHom f₀₁.symm) ⊗ₘ (eqToHom e₁₂ ≫ m₁₂ ≫ eqToHom f₁₂.symm)) ≫
        ((eqToHom f₀₁ ⊗ₘ eqToHom f₁₂) ≫ c' ≫ eqToHom f₀₂.symm) := by
  subst e₀₁ e₁₂ e₀₂ f₀₁ f₁₂ f₀₂
  simpa using h

end Conj

section GrothMap

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  {A : Type w} [PartialOrder A] {X Y : A ⥤ EnrichedCat.{w,u,w} V} (φ : X ⟶ Y)

omit [HasInitial V] in
theorem natEq {a b : A} (h : a ≤ b) :
    (X.map (homOfLE h)).comp V (φ.app b) = (φ.app a).comp V (Y.map (homOfLE h)) :=
  φ.naturality (homOfLE h)

/-- The value of `Groth(φ)` on objects: `(a, x) ↦ (a, φ_a x)`. -/
def grothMapObj (x : GrothObj X) : GrothObj Y := ⟨x.1, (φ.app x.1).obj x.2⟩

open Classical in
/-- The value of `Groth(φ)` on Hom objects. -/
def grothMapMap (x y : GrothObj X) :
    grothHom X x y ⟶ grothHom Y (grothMapObj φ x) (grothMapObj φ y) :=
  if h : x.1 ≤ y.1 then
    eqToHom (grothHom_of_le h) ≫ mapCore (natEq φ h) x.2 y.2 ≫
      eqToHom (grothHom_of_le (x := grothMapObj φ x) (y := grothMapObj φ y) h).symm
  else (grothHomIsInitial h).to _

theorem grothMapMap_of_le {x y : GrothObj X} (h : x.1 ≤ y.1) :
    grothMapMap φ x y = eqToHom (grothHom_of_le h) ≫ mapCore (natEq φ h) x.2 y.2 ≫
      eqToHom (grothHom_of_le (x := grothMapObj φ x) (y := grothMapObj φ y) h).symm := by
  unfold grothMapMap
  exact dite_eq_left h

variable [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- The functor `Groth(X) ⟶ Groth(Y)` induced by a map of diagrams `φ : X ⟶ Y`. -/
def grothMap : groth X ⟶ groth Y :=
  show EnrichedFunctor V (GrothObj X) (GrothObj Y) from
  { obj := grothMapObj φ
    map := grothMapMap φ
    map_id x := by
      change grothId X x ≫ grothMapMap φ x x = grothId Y (grothMapObj φ x)
      rw [grothMapMap_of_le φ le_rfl, grothId, grothId, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp, ← Category.assoc]
      exact congrArg (· ≫ _)
        (idCore_mapCore_nat (grothId_eq x.1) (grothId_eq x.1) (natEq φ le_rfl) x.2)
    map_comp x y z := by
      change grothComp X x y z ≫ grothMapMap φ x z =
        (grothMapMap φ x y ⊗ₘ grothMapMap φ y z) ≫
          grothComp Y (grothMapObj φ x) (grothMapObj φ y) (grothMapObj φ z)
      by_cases hxy : x.1 ≤ y.1
      · by_cases hyz : y.1 ≤ z.1
        · rw [grothComp_of_le hxy hyz, grothMapMap_of_le φ hxy, grothMapMap_of_le φ hyz,
            grothMapMap_of_le φ (hxy.trans hyz),
            grothComp_of_le (x := grothMapObj φ x) (y := grothMapObj φ y)
              (z := grothMapObj φ z) hxy hyz]
          exact conj_nat (grothHom_of_le hxy) (grothHom_of_le hyz)
            (grothHom_of_le (hxy.trans hyz))
            (grothHom_of_le (x := grothMapObj φ x) (y := grothMapObj φ y) hxy)
            (grothHom_of_le (x := grothMapObj φ y) (y := grothMapObj φ z) hyz)
            (grothHom_of_le (x := grothMapObj φ x) (y := grothMapObj φ z) (hxy.trans hyz))
            _ _ _ _ _
            (compCore_mapCore_nat (grothComp_eq hxy hyz) (grothComp_eq hxy hyz)
              (natEq φ hxy) (natEq φ hyz) (natEq φ (hxy.trans hyz)) x.2 y.2 z.2)
        · exact ((grothHomIsInitial hyz).isInitialObj (tensorLeft _) _).hom_ext _ _
      · exact ((grothHomIsInitial hxy).isInitialObj (tensorRight _) _).hom_ext _ _ }

@[simp] theorem grothMap_obj (x : GrothObj X) : (grothMap φ).obj x = grothMapObj φ x := rfl

end GrothMap


namespace GrothendieckCore

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

theorem mapCore_congr {X Y Z : Type w} [EnrichedCategory V X] [EnrichedCategory V Y]
    [EnrichedCategory V Z] {F : EnrichedFunctor V X Y} {K K' : EnrichedFunctor V Y Z}
    {L L' : EnrichedFunctor V X Z} (e : F.comp V K = L) (e' : F.comp V K' = L')
    (hK : K = K') (hL : L = L') (c : X) (d : Y) :
    mapCore e c d ≫ eqToHom (by subst hK hL; rfl) = mapCore e' c d := by
  subst hK hL
  exact Category.comp_id _

/-- `mapCore` along a transition functor is natural with respect to functors commuting with the
transition functors. -/
theorem mapCore_nat {X₀ X₁ X₂ Y₀ Y₁ Y₂ : Type w} [EnrichedCategory V X₀]
    [EnrichedCategory V X₁] [EnrichedCategory V X₂] [EnrichedCategory V Y₀]
    [EnrichedCategory V Y₁] [EnrichedCategory V Y₂]
    {F : EnrichedFunctor V X₀ X₁} {G : EnrichedFunctor V Y₀ Y₁} {MX : EnrichedFunctor V X₁ X₂}
    {MY : EnrichedFunctor V Y₁ Y₂} {F' : EnrichedFunctor V X₀ X₂} {G' : EnrichedFunctor V Y₀ Y₂}
    {K₀ : EnrichedFunctor V X₀ Y₀} {K : EnrichedFunctor V X₁ Y₁} {Ka : EnrichedFunctor V X₂ Y₂}
    (n₁ : F.comp V K = K₀.comp V G) (eY : G.comp V MY = G') (eX : F.comp V MX = F')
    (n₂ : MX.comp V Ka = K.comp V MY) (n₃ : F'.comp V Ka = K₀.comp V G') (c : X₀) (d : X₁)
    (Z : (G'.obj (K₀.obj c) ⟶[V] MY.obj (K.obj d)) = (Ka.obj (F'.obj c) ⟶[V] Ka.obj (MX.obj d))) :
    mapCore n₁ c d ≫ mapCore eY (K₀.obj c) (K.obj d) ≫ eqToHom Z =
      mapCore eX c d ≫ Ka.map _ _ := by
  subst eY eX
  have e₁ : F.comp V (K.comp V MY) = K₀.comp V (G.comp V MY) :=
    (functor_comp_assoc _ _ _).symm.trans ((congrArg (·.comp V MY) n₁).trans
      (functor_comp_assoc _ _ _))
  have h₁ := mapCore_comp e₁ n₁ rfl (functor_comp_assoc _ _ _) c d rfl
  erw [eqToHom_refl, Category.comp_id] at h₁
  have h₂ := mapCore_comp (functor_comp_assoc F MX Ka).symm rfl rfl rfl c d rfl
  erw [eqToHom_refl, Category.comp_id] at h₂
  have h₃ := mapCore_congr e₁ (functor_comp_assoc F MX Ka).symm n₂.symm n₃.symm c d
  rw [← h₂, ← h₃, h₁, mapCore_eq (rfl : G.comp V MY = G.comp V MY)]
  exact (congrArg (mapCore n₁ c d ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (eqToHom_trans _ _)))).trans (Category.assoc _ _ _).symm

end GrothendieckCore

section Stages

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {A : Type w} [PartialOrder A] {D E E' : EnrichedCat.{w,u,w} V}
  (FD : EnrichedFiltration A D) (FE : EnrichedFiltration A E) (FE' : EnrichedFiltration A E')

/-- A rank-preserving functor `D ⟶ E` on the stages `D≤a ⟶ E≤a`. -/
def stageMapOf (G : D ⟶ E) (hG : ∀ d, FE.rank (G.obj d) = FD.rank d) (a : A) :
    FD.stage a ⟶ FE.stage a :=
  show EnrichedFunctor V (FD.StageObj a) (FE.StageObj a) from
  { obj x := ⟨G.obj x.1, (hG x.1).trans_le x.2⟩
    map x y := G.map x.1 y.1
    map_id x := G.map_id x.1
    map_comp x y z := G.map_comp x.1 y.1 z.1 }

/-- The map of diagrams of stages induced by a rank-preserving functor. -/
def stageNat (G : D ⟶ E) (hG : ∀ d, FE.rank (G.obj d) = FD.rank d) :
    FD.stageFunctor ⟶ FE.stageFunctor where
  app a := stageMapOf FD FE G hG a
  naturality _ _ _ := EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦
    (Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)

theorem stageNat_comp (G : D ⟶ E) (hG : ∀ d, FE.rank (G.obj d) = FD.rank d) (G' : E ⟶ E')
    (hG' : ∀ e, FE'.rank (G'.obj e) = FE.rank e) :
    stageNat FD FE' (G ≫ G') (fun d ↦ (hG' _).trans (hG d)) =
      stageNat FD FE G hG ≫ stageNat FE FE' G' hG' := by
  ext a : 2
  exact EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ Category.comp_id _

theorem stageNat_congr {G G' : D ⟶ E} (h : G = G') (hG : ∀ d, FE.rank (G.obj d) = FD.rank d)
    (hG' : ∀ d, FE.rank (G'.obj d) = FD.rank d) : stageNat FD FE G hG = stageNat FD FE G' hG' := by
  subst h
  rfl

end Stages


section ConjMore

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

omit [MonoidalCategory V] in
theorem eqToHom_split {X₀ M H Q : V} (f : X₀ ⟶ M) (e : M = Q) (e₁ : M = H) (e₂ : H = Q) :
    f ≫ eqToHom e = (f ≫ eqToHom e₁) ≫ eqToHom e₂ := by
  subst e₁ e₂
  simp

theorem conj_unit {M₀₁ M₁₂ M₀₂ H₀₁ H₁₂ H₀₂ Q : V} (c : M₀₁ ⊗ M₁₂ ⟶ M₀₂)
    (e₀₁ : M₀₁ = H₀₁) (e₁₂ : M₁₂ = H₁₂) (e₀₂ : M₀₂ = H₀₂) (f₀₁ : H₀₁ = M₀₁)
    (f₁₂ : H₁₂ = M₁₂) (g : M₀₂ = Q) (f₀₂ : H₀₂ = Q) :
    c ≫ eqToHom e₀₂ = (eqToHom e₀₁ ⊗ₘ eqToHom e₁₂) ≫ ((eqToHom f₀₁ ⊗ₘ eqToHom f₁₂) ≫
      (𝟙 M₀₁ ▷ M₁₂ ≫ c ≫ eqToHom g) ≫ eqToHom f₀₂.symm) := by
  subst e₀₁ e₁₂ e₀₂ g
  simp

omit [MonoidalCategory V] in
theorem eqToHom_chain {M₀ M₁ M₂ M₃ : V} (e₁ : M₀ = M₁) (e₂ : M₁ = M₂) (e₃ : M₂ = M₃)
    (e₄ : M₃ = M₀) : (eqToHom e₁ ≫ eqToHom e₂ ≫ 𝟙 M₂ ≫ eqToHom e₃) ≫ eqToHom e₄ = 𝟙 M₀ := by
  subst e₁ e₂ e₃
  simp

omit [MonoidalCategory V] in
theorem conj_proj {H M H' N P Q R : V} (E : H = M) (E' : H' = N) (m₁ : M ⟶ N) (m₂ : N ⟶ P)
    (Z : P = Q) (m₃ : M ⟶ R) (m₄ : R ⟶ Q) (h : m₁ ≫ m₂ ≫ eqToHom Z = m₃ ≫ m₄) :
    ((eqToHom E ≫ m₁ ≫ eqToHom E'.symm) ≫ (eqToHom E' ≫ m₂)) ≫ eqToHom Z =
      (eqToHom E ≫ m₃) ≫ m₄ := by
  subst E E'
  simpa using h

end ConjMore

section Unit

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  {A : Type w} [PartialOrder A] {D : EnrichedCat.{w,u,w} V} (FD : EnrichedFiltration A D)

/-- The value of the unit `D ⟶ Groth(a ↦ D≤a)` on objects: `d ↦ (r d, d)`. -/
def grothUnitObj (d : D) : GrothObj FD.stageFunctor := ⟨FD.rank d, FD.stageMk d le_rfl⟩

theorem grothUnit_hom_eq {d d' : D} (h : FD.rank d ≤ FD.rank d') :
    (d ⟶[V] d') = grothHom FD.stageFunctor (grothUnitObj FD d) (grothUnitObj FD d') :=
  (grothHom_of_le (p := FD.stageFunctor) (x := grothUnitObj FD d) (y := grothUnitObj FD d')
    h).symm

open Classical in
/-- The value of the unit `D ⟶ Groth(a ↦ D≤a)` on Hom objects. -/
def grothUnitMap (d d' : D) :
    (d ⟶[V] d') ⟶ grothHom FD.stageFunctor (grothUnitObj FD d) (grothUnitObj FD d') :=
  if h : FD.rank d ≤ FD.rank d' then eqToHom (grothUnit_hom_eq FD h)
  else (FD.isInitial_hom d d' h).some.to _

theorem grothUnitMap_of_le {d d' : D} (h : FD.rank d ≤ FD.rank d') :
    grothUnitMap FD d d' = eqToHom (grothUnit_hom_eq FD h) := by
  unfold grothUnitMap
  exact dite_eq_left h

variable [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- The unit `D ⟶ Groth(a ↦ D≤a)`, `d ↦ (r d, d)`. -/
def grothUnit : D ⟶ groth FD.stageFunctor :=
  show EnrichedFunctor V D (GrothObj FD.stageFunctor) from
  { obj := grothUnitObj FD
    map := grothUnitMap FD
    map_id d := by
      change eId V d ≫ grothUnitMap FD d d = grothId FD.stageFunctor (grothUnitObj FD d)
      rw [grothUnitMap_of_le FD le_rfl, grothId, idCore]
      exact eqToHom_split _ _ _ _
    map_comp d d' d'' := by
      change eComp V d d' d'' ≫ grothUnitMap FD d d'' =
        (grothUnitMap FD d d' ⊗ₘ grothUnitMap FD d' d'') ≫ grothComp FD.stageFunctor _ _ _
      by_cases h : FD.rank d ≤ FD.rank d'
      · by_cases h' : FD.rank d' ≤ FD.rank d''
        · rw [grothUnitMap_of_le FD h, grothUnitMap_of_le FD h', grothUnitMap_of_le FD (h.trans h'),
            grothComp_of_le (x := grothUnitObj FD d) (y := grothUnitObj FD d')
              (z := grothUnitObj FD d'') h h', compCore]
          exact conj_unit (eComp V d d' d'') (grothUnit_hom_eq FD h) (grothUnit_hom_eq FD h')
            (grothUnit_hom_eq FD (h.trans h'))
            (grothHom_of_le (x := grothUnitObj FD d) (y := grothUnitObj FD d') h)
            (grothHom_of_le (x := grothUnitObj FD d') (y := grothUnitObj FD d'') h') _
            (grothHom_of_le (x := grothUnitObj FD d) (y := grothUnitObj FD d'') (h.trans h'))
        · exact ((FD.isInitial_hom d' d'' h').some.isInitialObj (tensorLeft _) _).hom_ext _ _
      · exact ((FD.isInitial_hom d d' h).some.isInitialObj (tensorRight _) _).hom_ext _ _ }

end Unit

section Counit

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  {A : Type w} [PartialOrder A]

/-- The map of diagrams `(a ↦ Groth(X)≤a) ⟶ X` given by the functors `π_a`. -/
def grothProjNat (X : A ⥤ EnrichedCat.{w,u,w} V) : (grothFiltration X).stageFunctor ⟶ X where
  app a := grothProj X a
  naturality _ _ f := stageInclusion_grothProj f.le

/-- The unit followed by the functors `π_a` is the identity of the diagram of stages. -/
theorem stageNat_grothUnit_grothProjNat {D : EnrichedCat.{w,u,w} V}
    (FD : EnrichedFiltration A D) :
    stageNat FD (grothFiltration FD.stageFunctor) (grothUnit FD) (fun _ ↦ rfl) ≫
      grothProjNat FD.stageFunctor = 𝟙 _ := by
  ext a : 2
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
  by_cases h : FD.rank x.1 ≤ FD.rank y.1
  · change (grothUnitMap FD x.1 y.1 ≫ grothProjMap a ⟨grothUnitObj FD x.1, x.2⟩
      ⟨grothUnitObj FD y.1, y.2⟩) ≫ _ = 𝟙 _
    rw [grothUnitMap_of_le FD h, grothProjMap_of_le (p := FD.stageFunctor) a
      ⟨grothUnitObj FD x.1, x.2⟩ ⟨grothUnitObj FD y.1, y.2⟩ h, mapCore_eq]
    exact eqToHom_chain _ _ _ _
  · exact (FD.isInitial_hom _ _ h).some.hom_ext _ _

/-- The functors `π_a` are natural with respect to maps of diagrams. -/
theorem stageNat_grothMap_grothProjNat {X Y : A ⥤ EnrichedCat.{w,u,w} V} (φ : X ⟶ Y) :
    stageNat (grothFiltration X) (grothFiltration Y) (grothMap φ) (fun _ ↦ rfl) ≫
      grothProjNat Y = grothProjNat X ≫ φ := by
  ext a : 2
  refine EnrichedFunctor.ext _ (fun x ↦ ?_) fun x y ↦ ?_
  · exact congrArg (fun G : X.obj x.1.1 ⟶ Y.obj a ↦ G.obj x.1.2) (natEq φ x.2).symm
  · by_cases h : x.1.1 ≤ y.1.1
    · change (grothMapMap φ x.1 y.1 ≫ grothProjMap a ⟨grothMapObj φ x.1, x.2⟩
        ⟨grothMapObj φ y.1, y.2⟩) ≫ _ = grothProjMap a x y ≫ (φ.app a).map _ _
      rw [grothMapMap_of_le φ h, grothProjMap_of_le (p := Y) a ⟨grothMapObj φ x.1, x.2⟩
        ⟨grothMapObj φ y.1, y.2⟩ h, grothProjMap_of_le (p := X) a x y h]
      exact conj_proj _ _ _ _ _ _ _ (mapCore_nat (natEq φ h) (grothComp_eq h y.2)
        (grothComp_eq h y.2) (natEq φ y.2) (natEq φ (h.trans y.2)) x.1.2 y.1.2 _)
    · exact (grothHomIsInitial h).hom_ext _ _

end Counit


section Lifting

namespace FilteredResolution

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory (EnrichedCat.{w,u,w} V)]
  {I : Type w} {S T : I → V} (i : ∀ k, S k ⟶ T k)
  (hC : cofibrations (EnrichedCat.{w,u,w} V) =
    weakSaturation.{w} (ofHoms (enrichedGenerator.{w,w,u} S T i)))
  {A : Type w} [PartialOrder A]

omit [MonoidalCategory V] [HasInitial V] in
theorem rlp_eqToHom (W : MorphismProperty V) {P Q : V} (e : P = Q) : W.rlp (eqToHom e) := by
  subst e
  exact W.rlp.id_mem _

include hC in
/-- A pointwise trivial fibration of diagrams induces a trivial fibration of Grothendieck
constructions. -/
theorem trivialFibrations_grothMap {X Y : A ⥤ EnrichedCat.{w,u,w} V} (p : X ⟶ Y)
    (hp : ∀ a, trivialFibrations _ (p.app a)) : trivialFibrations _ (grothMap p) := by
  rw [trivialFibrations_iff i hC]
  refine ⟨fun y ↦ ?_, fun x y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := ((trivialFibrations_iff i hC _).1 (hp y.1)).1 y.2
    exact ⟨⟨y.1, x⟩, Sigma.ext rfl (heq_of_eq hx)⟩
  · change (ofHoms i).rlp (grothMapMap p x y)
    by_cases h : x.1 ≤ y.1
    · rw [grothMapMap_of_le p h, mapCore_eq]
      have hm := ((trivialFibrations_iff i hC _).1 (hp y.1)).2 ((X.map (homOfLE h)).obj x.2) y.2
      exact (ofHoms i).rlp.comp_mem _ _ (rlp_eqToHom _ _) ((ofHoms i).rlp.comp_mem _ _
        ((ofHoms i).rlp.comp_mem _ _ hm (rlp_eqToHom _ _)) (rlp_eqToHom _ _))
    · have : IsIso (grothMapMap p x y) :=
        ⟨⟨(grothHomIsInitial (p := Y) (x := grothMapObj p x) (y := grothMapObj p y) h).to _,
          (grothHomIsInitial h).hom_ext _ _,
          (grothHomIsInitial (p := Y) (x := grothMapObj p x) (y := grothMapObj p y) h).hom_ext
            _ _⟩⟩
      exact rlp_of_isIso _ _

include hC in
/-- HTT Lemma A.3.5.9, key step: the diagram of stages of a cofibrant `A`-filtered enriched
category is projectively cofibrant. -/
theorem stageCofibrancy : StageCofibrancy V A := by
  intro D FD hD
  rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp] at hD
  intro X Y p ⟨hf, hw⟩
  have hD' := hD _ (trivialFibrations_grothMap i hC p fun a ↦ ⟨hf a, hw a⟩)
  refine ⟨fun {f g} sq ↦ ?_⟩
  have sq' : CommSq (initial.to (groth X)) (initial.to D) (grothMap p)
      (grothUnit FD ≫ grothMap g) := ⟨initialIsInitial.hom_ext _ _⟩
  have hL : ∀ d, (grothFiltration X).rank (sq'.lift.obj d) = FD.rank d := fun d ↦
    congrArg (fun G : D ⟶ groth Y ↦ (G.obj d).1) sq'.fac_right
  refine CommSq.HasLift.mk' ⟨stageNat FD (grothFiltration X) sq'.lift hL ≫ grothProjNat X,
    (Functor.isInitialConst A initialIsInitial).hom_ext _ _, ?_⟩
  have e₁ := stageNat_comp FD (grothFiltration X) (grothFiltration Y) sq'.lift hL (grothMap p)
    (fun _ ↦ rfl)
  have e₂ := stageNat_congr FD (grothFiltration Y) sq'.fac_right (fun d ↦ hL d) (fun _ ↦ rfl)
  have e₃ := stageNat_comp FD (grothFiltration FD.stageFunctor) (grothFiltration Y)
    (grothUnit FD) (fun _ ↦ rfl) (grothMap g) (fun _ ↦ rfl)
  calc (stageNat FD (grothFiltration X) sq'.lift hL ≫ grothProjNat X) ≫ p
      = stageNat FD (grothFiltration X) sq'.lift hL ≫
          (stageNat (grothFiltration X) (grothFiltration Y) (grothMap p) (fun _ ↦ rfl) ≫
            grothProjNat Y) :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (stageNat_grothMap_grothProjNat p).symm)
    _ = (stageNat FD (grothFiltration FD.stageFunctor) (grothUnit FD) (fun _ ↦ rfl) ≫
          stageNat (grothFiltration FD.stageFunctor) (grothFiltration Y) (grothMap g)
            (fun _ ↦ rfl)) ≫ grothProjNat Y :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ grothProjNat Y) (e₁.symm.trans
          (e₂.trans e₃)))
    _ = g := by
        rw [Category.assoc, stageNat_grothMap_grothProjNat, ← Category.assoc,
          stageNat_grothUnit_grothProjNat, Category.id_comp]

variable [ModelCategory V] [IsLocallyPresentable.{w} V] [HasColimitsOfSize.{w,w} V]
  [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorLeft Z)]
  [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorRight Z)]
  (hI : weakSaturation.{w} (ofHoms i) = cofibrations V)

include hI hC in
/-- HTT Lemma A.3.5.9: every `A`-filtered enriched category has a cofibrant resolution, for the
model structure on `V`-enriched categories with the generating cofibrations of HTT Proposition
A.3.2.4. -/
theorem cofibrantResolutionsExist : EnrichedFiltration.CofibrantResolutionsExist V A :=
  cofibrantResolutionsExist_of_stageCofibrancy i hI hC (stageCofibrancy i hC)

end FilteredResolution

end Lifting

section HomotopyColimit

namespace FilteredResolution

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory V] [ModelCategory (EnrichedCat.{w,u,w} V)]
  [IsLocallyPresentable.{w} V] [HasColimitsOfSize.{w,w} V]
  [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorLeft Z)]
  [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorRight Z)]
  {I : Type w} {S T : I → V} (i : ∀ k, S k ⟶ T k)
  (hI : weakSaturation.{w} (ofHoms i) = cofibrations V)
  (hC : cofibrations (EnrichedCat.{w,u,w} V) =
    weakSaturation.{w} (ofHoms (enrichedGenerator.{w,w,u} S T i)))
  {A : Type w} [PartialOrder A] {C : EnrichedCat.{w,u,w} V} (F : EnrichedFiltration A C)
  [IsCofibrant (𝟙_ V)] {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C))
  (hψ : ∀ w, F.rank ((ψ w).obj EnrichedFiltration.arrowSource) ≤
    F.rank ((ψ w).obj EnrichedFiltration.arrowTarget))
  [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] [HasPushouts (EnrichedCat.{w,u,w} V)]
  {E : EnrichedCat.{w,u,w} V} (j : walkingArrow (𝟙_ V) ⟶ E)
  [(weakEquivalences V).IsMonoidal]
  (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
  (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) [Cofibration j]
  [HasColimitsOfShape A (EnrichedCat.{w,u,w} V)]

include hI hC hψ hW hProper in
omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
/-- HTT Proposition A.3.5.10: for an `A`-filtered enriched category `C` and a family `ψ` of
morphisms of `C`, the cocone `χ_W ⟶ C[W⁻¹]` of Remark A.3.5.8 exhibits `C[W⁻¹]` as a homotopy
colimit of `χ_W`. The cofibrant resolution of Lemma A.3.5.9 is supplied by
`cofibrantResolutionsExist`. -/
theorem isHomotopyColimit_localizedCocone :
    IsHomotopyColimit (F.localizedCocone j ψ) :=
  EnrichedFiltration.isHomotopyColimit_localizedCocone ψ hψ j hW hProper
    (cofibrantResolutionsExist i hC hI)

include hI hC hW hProper in
omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
/-- HTT Proposition A.3.5.10 when the unit of `V` admits no map to an initial object: no
condition on the family is needed. -/
theorem isHomotopyColimit_localizedCocone_of_unit
    (hUnit : ∀ X : V, IsInitial X → IsEmpty (𝟙_ V ⟶ X)) :
    IsHomotopyColimit (F.localizedCocone j ψ) :=
  isHomotopyColimit_localizedCocone i hI hC F ψ
    (fun w ↦ F.rank_source_le_rank_target hUnit (ψ w)) j hW hProper

end FilteredResolution

end HomotopyColimit

end

end HigherToposTheory.EnrichedModel
