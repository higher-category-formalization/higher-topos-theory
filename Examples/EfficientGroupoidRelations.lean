module

import HigherToposTheory.Chapter6.OrdinaryEfficientGroupoids
import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# Concrete Examples and Discriminating Controls for HTT §6.4.3 (`6.4.3.1`, `6.4.3.2`, `6.4.3.3`)

We work in the small skeleton category `FinSetCat` of finite sets (`card : ℕ`, morphisms
`Fin A.card → Fin B.card`), which admits all pullbacks (`HasPullbacks FinSetCat`).

1. **Positive witness — non-trivial parity equivalence relation on `Fin 4` (HTT 6.4.3.1 & 6.4.3.3)**:
   - `parityRel : InternalEquivalenceRelation FinSetCat` has carrier `⟨4⟩` and relation `⟨8⟩`
     consisting of pairs `(a, b) ∈ Fin 4 × Fin 4` with `a ≡ b (mod 2)` — strictly between the
     equality relation (`card = 4`) and the total relation (`card = 16`).
   - Its associated simplicial object `parityGroupoid := groupoidSimplicialObjectOfRelation parityRel`
     is a `1`-efficient groupoid object of `nerve FinSetCat` (`IsNEfficientGroupoid 1`), hence
     also `2`-efficient (`IsNEfficientGroupoid 2`) and `∞`-efficient (`IsEfficientGroupoid ⊤`).
   - We also exhibit an explicit binary product limit cone `Fin 16 = Fin 4 × Fin 4` in
     `nerve FinSetCat` and instantiate `isNEfficientGroupoid_iff_isTruncatedMorphism_of_productCone`
     directly on the matching map `Fin 8 → Fin 16` (`IsTruncatedMorphism (-1)`).
   - We verify the `InternalEquivalenceRelation` round-trip and the categorical equivalence
     `isCategoricalEquivalence_oneEfficientGroupoidNerveComparison FinSetCat`.

2. **Discriminating negative control — delooping `B(ℤ/2ℤ)` in `FinSetCat` (HTT 6.4.3.1, 6.4.3.2, 6.4.3.3)**:
   - `deloopingZ2 : SimplicialObject FinSetCat` has `U_n ≅ { c : Fin (n + 1) → Bool // c 0 = false }`
     (so `U_0` has size `1`, `U_1` has size `2`, `U_2` has size `4`, …).
   - It IS a groupoid object in `nerve FinSetCat` (`IsGroupoidObject`), IS `2`-efficient
     (`IsNEfficientGroupoid 2`), and IS `∞`-efficient (`IsEfficientGroupoid ⊤`, HTT Remark 6.4.3.2).
   - Yet it is **NOT** `1`-efficient (`¬ IsNEfficientGroupoid 1`): the two face maps `d₁, d₀ : U_1 → U_0`
     map a 2-element set to a 1-element set and therefore fail `JointlyMono₂`.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (endpointPair IsFinal)
open scoped Simplicial

namespace HigherToposTheory.Examples.EfficientGroupoidRelations

noncomputable section

/-- Small skeleton of finite sets, with objects `card : ℕ` and morphisms `Fin A.card → Fin B.card`. -/
structure FinSetCat : Type 0 where
  card : ℕ

instance : SmallCategory FinSetCat where
  Hom A B := Fin A.card → Fin B.card
  id _ := id
  comp f g := g ∘ f

private abbrev finSetPullbackCarrier {A B C : FinSetCat} (f : A ⟶ C) (g : B ⟶ C) : Type 0 :=
  { p : Fin A.card × Fin B.card // f p.1 = g p.2 }

private instance {A B C : FinSetCat} (f : A ⟶ C) (g : B ⟶ C) :
    Fintype (finSetPullbackCarrier f g) := by
  dsimp only [finSetPullbackCarrier]
  infer_instance

private def finSetPullbackCone {A B C : FinSetCat} (f : A ⟶ C) (g : B ⟶ C) :
    PullbackCone f g :=
  let e := Fintype.equivFin (finSetPullbackCarrier f g)
  PullbackCone.mk
    (W := ⟨Fintype.card (finSetPullbackCarrier f g)⟩)
    (fun i ↦ (e.symm i).1.1)
    (fun i ↦ (e.symm i).1.2)
    (funext fun i ↦ (e.symm i).2)

private def finSetPullbackIsLimit {A B C : FinSetCat} (f : A ⟶ C) (g : B ⟶ C) :
    IsLimit (finSetPullbackCone f g) := by
  let e := Fintype.equivFin (finSetPullbackCarrier f g)
  refine PullbackCone.IsLimit.mk (funext fun i ↦ (e.symm i).2)
    (fun s x ↦ e ⟨(s.fst x, s.snd x), congrFun s.condition x⟩)
    (fun s ↦ funext fun x ↦ by
      change ((e.symm (e ⟨(s.fst x, s.snd x), congrFun s.condition x⟩)).1).1 = s.fst x
      rw [Equiv.symm_apply_apply])
    (fun s ↦ funext fun x ↦ by
      change ((e.symm (e ⟨(s.fst x, s.snd x), congrFun s.condition x⟩)).1).2 = s.snd x
      rw [Equiv.symm_apply_apply])
    (fun s m hm1 hm2 ↦ funext fun x ↦ by
      apply e.symm.injective
      rw [Equiv.symm_apply_apply]
      apply Subtype.ext
      exact Prod.ext (congrFun hm1 x) (congrFun hm2 x))

instance : HasPullbacks FinSetCat := by
  have : ∀ {X Y Z : FinSetCat} (f : X ⟶ Z) (g : Y ⟶ Z), HasLimit (cospan f g) :=
    fun f g ↦ HasLimit.mk ⟨finSetPullbackCone f g, finSetPullbackIsLimit f g⟩
  exact hasPullbacks_of_hasLimit_cospan FinSetCat

/-! ### 1. Positive witness: non-trivial parity equivalence relation on `Fin 4` -/

private def parityFst : (⟨8⟩ : FinSetCat) ⟶ ⟨4⟩ :=
  fun i ↦ ⟨i.val / 2, by have hi : i.val < 8 := i.isLt; dsimp only; omega⟩

private def paritySnd : (⟨8⟩ : FinSetCat) ⟶ ⟨4⟩ :=
  fun i ↦ ⟨(i.val / 2 + 2 * (i.val % 2)) % 4, by dsimp only; omega⟩

private theorem parity_symm_aux :
    ∀ a b : Fin 4, ∀ r : Fin 8,
      r.val / 2 = a.val → (r.val / 2 + 2 * (r.val % 2)) % 4 = b.val →
      ((2 * b.val + r.val % 2) / 2 + 2 * ((2 * b.val + r.val % 2) % 2)) % 4 = a.val := by
  decide

private theorem parity_trans_aux :
    ∀ a b c : Fin 4, ∀ r1 r2 : Fin 8,
      r1.val / 2 = a.val → (r1.val / 2 + 2 * (r1.val % 2)) % 4 = b.val →
      r2.val / 2 = b.val → (r2.val / 2 + 2 * (r2.val % 2)) % 4 = c.val →
      ((2 * a.val + (r1.val % 2 + r2.val % 2) % 2) / 2 +
        2 * ((2 * a.val + (r1.val % 2 + r2.val % 2) % 2) % 2)) % 4 = c.val := by
  decide

/-- The parity equivalence relation `a ≡ b (mod 2)` on `Fin 4` (`R = Fin 8`, strictly between
equality `Fin 4` and the total relation `Fin 16`). -/
def parityRel : InternalEquivalenceRelation FinSetCat where
  obj := ⟨4⟩
  rel := ⟨8⟩
  fst := parityFst
  snd := paritySnd
  isHomEquivalenceRelation := by
    refine ⟨⟨fun {W} f g h1 h2 ↦ funext fun w ↦ Fin.ext ?_⟩, fun W ↦ ?_⟩
    · have hf1 := congrArg Fin.val (congrFun h1 w)
      have hf2 := congrArg Fin.val (congrFun h2 w)
      dsimp only [parityFst, paritySnd, CategoryStruct.comp, Function.comp_apply] at hf1 hf2
      have hlt1 : (f w).val < 8 := (f w).isLt
      have hlt2 : (g w).val < 8 := (g w).isLt
      omega
    · refine ⟨fun a ↦ ⟨fun w ↦ ⟨2 * (a w).val, by have ha : (a w).val < 4 := (a w).isLt; dsimp only; omega⟩, ?_, ?_⟩,
        ?_, ?_⟩
      · funext w; apply Fin.ext; dsimp [parityFst, CategoryStruct.comp]; omega
      · funext w; apply Fin.ext; dsimp [paritySnd, CategoryStruct.comp]
        have ha : (a w).val < 4 := (a w).isLt; omega
      · rintro a b ⟨r, hr1, hr2⟩
        refine ⟨fun w ↦ ⟨2 * ((b w).val) + (r w).val % 2,
            by have hb : (b w).val < 4 := (b w).isLt; dsimp only; omega⟩, ?_, ?_⟩
        · funext w; apply Fin.ext
          have hb := congrArg Fin.val (congrFun hr2 w)
          dsimp [parityFst, paritySnd, CategoryStruct.comp] at hb ⊢
          have hblt : (b w).val < 4 := (b w).isLt; omega
        · funext w; apply Fin.ext
          have ha := congrArg Fin.val (congrFun hr1 w)
          have hb := congrArg Fin.val (congrFun hr2 w)
          dsimp [parityFst, paritySnd, CategoryStruct.comp] at ha hb ⊢
          exact parity_symm_aux (a w) (b w) (r w) ha hb
      · rintro a b c ⟨r1, hr1a, hr1b⟩ ⟨r2, hr2b, hr2c⟩
        refine ⟨fun w ↦ ⟨2 * (a w).val + ((r1 w).val % 2 + (r2 w).val % 2) % 2,
            by have ha : (a w).val < 4 := (a w).isLt; dsimp only; omega⟩, ?_, ?_⟩
        · funext w; apply Fin.ext
          dsimp [parityFst, CategoryStruct.comp]
          have halt : (a w).val < 4 := (a w).isLt; omega
        · funext w; apply Fin.ext
          have ha := congrArg Fin.val (congrFun hr1a w)
          have hb1 := congrArg Fin.val (congrFun hr1b w)
          have hb2 := congrArg Fin.val (congrFun hr2b w)
          have hc := congrArg Fin.val (congrFun hr2c w)
          dsimp [parityFst, paritySnd, CategoryStruct.comp] at ha hb1 hb2 hc ⊢
          exact parity_trans_aux (a w) (b w) (c w) (r1 w) (r2 w) ha hb1 hb2 hc

/-- The associated 1-efficient groupoid object in `nerve FinSetCat`. -/
def parityGroupoidObj : SimplicialObject FinSetCat :=
  groupoidSimplicialObjectOfRelation parityRel

def parityGroupoid : SimplicialObjectIn (nerve FinSetCat) :=
  ordinarySimplicialObjectToNerve parityGroupoidObj

theorem parityRel_nontrivial :
    parityRel.rel.card ≠ parityRel.obj.card ∧
    parityRel.rel.card ≠ parityRel.obj.card * parityRel.obj.card := by
  decide

theorem parityGroupoid_isOneEfficient : IsNEfficientGroupoid 1 parityGroupoid :=
  isNEfficientGroupoid_one_of_relation parityRel

theorem parityGroupoid_isTwoEfficient : IsNEfficientGroupoid 2 parityGroupoid :=
  parityGroupoid_isOneEfficient.mono (by decide)

theorem parityGroupoid_isInfEfficient : IsEfficientGroupoid ⊤ parityGroupoid :=
  (isEfficientGroupoid_top parityGroupoid).2 parityGroupoid_isOneEfficient.isGroupoidObject

private def pairIsoDiscrete :
    endpointPair.{0} ≅ nerve (Discrete (ULift.{0} Bool)) where
  hom :=
    { app := fun _ ↦ ↾fun b ↦ (Functor.const _).obj ⟨b⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ ↾fun c ↦ (c.obj 0).as
      naturality := fun _ _ f ↦ by
        apply ConcreteCategory.hom_ext
        intro c
        exact (c.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0)))).eq.symm }
  hom_inv_id := rfl
  inv_hom_id := by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro c
    exact CategoryTheory.Functor.ext (fun i : Fin (n + 1) ↦
      Discrete.ext (c.map (homOfLE (Fin.zero_le i))).eq)
      (fun _ _ _ ↦ Subsingleton.elim _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_of_iso {K K' C : SSet.{0}} (e : K' ≅ K)
    {f : simplicialJoin (Δ[0] : SSet.{0}) K ⟶ C} (hf : IsLimitDiagram f) :
    IsLimitDiagram (simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (Δ[0] : SSet.{0})) e.hom) ≫ f) := by
  let p := simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ f
  let g : simplicialJoin (Δ[0] : SSet.{0}) K' ⟶ C :=
    simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (Δ[0] : SSet.{0})) e.hom) ≫ f
  have hcomp : simplicialJoinInr (Δ[0] : SSet.{0}) K' ≫ g = e.hom ≫ p := by
    dsimp only [g, p]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
  have hInv : e.inv ≫ e.hom ≫ p = p := by
    rw [← Category.assoc, e.inv_hom_id, Category.id_comp]
  let eOver : simplicialOvercategory p ≅ simplicialOvercategory (e.hom ≫ p) :=
    { hom := simplicialOvercategoryRestrict e.hom rfl
      inv := simplicialOvercategoryRestrict e.inv hInv
      hom_inv_id := by
        apply (simplicialOvercategoryHomEquiv p _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_restrict]
        have hleg : (simplicialOvercategoryHomEquiv _ _
            (simplicialOvercategoryRestrict e.hom (rfl : e.hom ≫ p = e.hom ≫ p))).val =
            simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (simplicialOvercategory p)) e.hom) ≫
              (simplicialOvercategoryHomEquiv p _ (𝟙 _)).val := by
          simpa only [Category.id_comp] using
            simplicialOvercategoryHomEquiv_restrict e.hom rfl (𝟙 _)
        rw [hleg, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
        have hid : Prod.mkHom (𝟙 (simplicialOvercategory p)) e.inv ≫
            Prod.mkHom (𝟙 (simplicialOvercategory p)) e.hom =
            𝟙 (simplicialOvercategory p, K) := by
          apply Prod.ext
          · exact Category.id_comp _
          · exact e.inv_hom_id
        rw [hid, CategoryTheory.Functor.map_id, Category.id_comp]
      inv_hom_id := by
        apply (simplicialOvercategoryHomEquiv (e.hom ≫ p) _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_restrict]
        have hleg : (simplicialOvercategoryHomEquiv _ _
            (simplicialOvercategoryRestrict e.inv hInv)).val =
            simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (simplicialOvercategory (e.hom ≫ p))) e.inv) ≫
              (simplicialOvercategoryHomEquiv (e.hom ≫ p) _ (𝟙 _)).val := by
          simpa only [Category.id_comp] using
            simplicialOvercategoryHomEquiv_restrict e.inv hInv (𝟙 _)
        have hid : Prod.mkHom (𝟙 (simplicialOvercategory (e.hom ≫ p))) e.hom ≫
            Prod.mkHom (𝟙 (simplicialOvercategory (e.hom ≫ p))) e.inv =
            𝟙 (simplicialOvercategory (e.hom ≫ p), K') := by
          apply Prod.ext
          · exact Category.id_comp _
          · exact e.hom_inv_id
        calc
          _ = (simplicialJoinBifunctor.map
                (Prod.mkHom (𝟙 (simplicialOvercategory (e.hom ≫ p))) e.hom) ≫
              simplicialJoinBifunctor.map
                (Prod.mkHom (𝟙 (simplicialOvercategory (e.hom ≫ p))) e.inv)) ≫
              (simplicialOvercategoryHomEquiv (e.hom ≫ p) _ (𝟙 _)).val := by
            rw [hleg, Category.assoc]
          _ = simplicialJoinBifunctor.map
                (Prod.mkHom (𝟙 (simplicialOvercategory (e.hom ≫ p))) e.hom ≫
                  Prod.mkHom (𝟙 (simplicialOvercategory (e.hom ≫ p))) e.inv) ≫
              (simplicialOvercategoryHomEquiv (e.hom ≫ p) _ (𝟙 _)).val := by
            rw [← CategoryTheory.Functor.map_comp]
          _ = _ := by rw [hid, CategoryTheory.Functor.map_id, Category.id_comp] }
  have hc : eOver.hom.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) =
      (simplicialOvercategoryVertexEquiv (e.hom ≫ p)).symm ⟨g, hcomp⟩ := by
    apply (simplicialOvercategoryVertexEquiv (e.hom ≫ p)).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    have h1 : SSet.yonedaEquiv.symm
        (eOver.hom.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩)) =
        SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) ≫ eOver.hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialOvercategoryVertexEquiv_apply, h1, simplicialOvercategoryHomEquiv_restrict]
    have hvf : SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) =
        (simplicialOvercategoryHomEquiv p Δ[0]).symm ⟨f, rfl⟩ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact simplicialOvercategoryVertexEquiv_symm_apply p ⟨f, rfl⟩
    rw [hvf, Equiv.apply_symm_apply]
  have hf' : IsInfinityLimit p ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) :=
    (isInfinityLimit_iff_isLimitDiagram p _).2 (by simpa only [Equiv.apply_symm_apply] using hf)
  have hfin : IsInfinityLimit (e.hom ≫ p)
      ((simplicialOvercategoryVertexEquiv (e.hom ≫ p)).symm ⟨g, hcomp⟩) := by
    rw [← hc]
    exact IsFinal.map_iso hf' eOver
  have hlim := (isInfinityLimit_iff_isLimitDiagram (e.hom ≫ p)
    ((simplicialOvercategoryVertexEquiv (e.hom ≫ p)).symm ⟨g, hcomp⟩)).1 hfin
  simpa only [Equiv.apply_symm_apply] using hlim

set_option backward.isDefEq.respectTransparency false in
/-- Direct instantiation of HTT Definition 6.4.3.1 (`isNEfficientGroupoid_iff_isTruncatedMorphism_of_productCone`)
using an explicit binary product limit cone `Fin 16 = Fin 4 × Fin 4` in `nerve FinSetCat`. -/
theorem parityGroupoid_matchingEdge_negOneTruncated :
    let F : Discrete (ULift.{0} Bool) ⥤ FinSetCat := Discrete.functor fun _ ↦ (⟨4⟩ : FinSetCat)
    let cProd : Cone F :=
      { pt := ⟨16⟩
        π := Discrete.natTrans fun b ↦
          if b.as.down then fun i : Fin 16 ↦ ⟨i.val % 4, by change _ < 4; omega⟩
          else fun i : Fin 16 ↦ ⟨i.val / 4, by have hi : i.val < 16 := i.isLt; change _ < 4; omega⟩ }
    let q0 := simplicialOvercategoryVertexEquiv (nerveMap F)
      ((nerveConeIso F).hom.app (op ⦋0⦌) (nerveVertex cProd))
    let q : simplicialLeftCone endpointPair.{0} ⟶ nerve FinSetCat :=
      simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (Δ[0] : SSet.{0})) pairIsoDiscrete.hom) ≫ q0.val
    ∃ hq : simplicialJoinInr (Δ[0] : SSet.{0}) endpointPair.{0} ≫ q =
        SSet.const (SSet.yonedaEquiv (parityGroupoid.degree 0)),
      IsLimitDiagram q ∧
      ∃ f : SSet.Edge (groupoidPairVertex parityGroupoid)
        ((simplicialOvercategoryVertexEquiv _).symm ⟨q, hq⟩),
        IsTruncatedMorphism (-1)
          (f.map (simplicialOvercategoryProjection
            (SSet.const (SSet.yonedaEquiv (parityGroupoid.degree 0)) :
              endpointPair.{0} ⟶ nerve FinSetCat))) := by
  intro F cProd q0 q
  have hLimC : IsLimit cProd :=
    { lift := fun s w ↦
        ⟨4 * (s.π.app (Discrete.mk (ULift.up false)) w).val +
          (s.π.app (Discrete.mk (ULift.up true)) w).val, by
          have h0 : (s.π.app (Discrete.mk (ULift.up false)) w).val < 4 :=
            (s.π.app (Discrete.mk (ULift.up false)) w).isLt
          have h1 : (s.π.app (Discrete.mk (ULift.up true)) w).val < 4 :=
            (s.π.app (Discrete.mk (ULift.up true)) w).isLt
          dsimp only [cProd]; omega⟩
      fac := fun s ⟨⟨b⟩⟩ ↦ by
        cases b
        · funext w; apply Fin.ext
          dsimp [cProd, CategoryStruct.comp]
          have h1 : (s.π.app (Discrete.mk (ULift.up true)) w).val < 4 :=
            (s.π.app (Discrete.mk (ULift.up true)) w).isLt
          omega
        · funext w; apply Fin.ext
          dsimp [cProd, CategoryStruct.comp]
          have h1 : (s.π.app (Discrete.mk (ULift.up true)) w).val < 4 :=
            (s.π.app (Discrete.mk (ULift.up true)) w).isLt
          omega
      uniq := fun s m hm ↦ funext fun w ↦ Fin.ext (by
        have h0 := congrArg Fin.val (congrFun (hm (Discrete.mk (ULift.up false))) w)
        have h1 := congrArg Fin.val (congrFun (hm (Discrete.mk (ULift.up true))) w)
        dsimp [cProd, CategoryStruct.comp] at h0 h1
        change (m w).val = 4 * (s.π.app (Discrete.mk (ULift.up false)) w).val +
          (s.π.app (Discrete.mk (ULift.up true)) w).val
        have hmLt : (m w).val < 16 := (m w).isLt
        omega) }
  have hLimDiag : IsLimitDiagram q0.val := by
    have hfin : IsFinal (nerve (Cone F)) (nerveVertex cProd) :=
      (isFinal_nerve_iff_nonempty_isTerminal cProd).2 ⟨cProd.isLimitEquivIsTerminal hLimC⟩
    have hinf : IsInfinityLimit (nerveMap F)
        ((nerveConeIso F).hom.app (op ⦋0⦌) (nerveVertex cProd)) :=
      IsFinal.map_iso hfin (nerveConeIso F)
    exact (isInfinityLimit_iff_isLimitDiagram (nerveMap F) _).1 hinf
  have hDeg0 : SSet.yonedaEquiv (parityGroupoid.degree 0) = nerveVertex (⟨4⟩ : FinSetCat) := by
    rw [SimplicialObjectIn.yonedaEquiv_degree]
    dsimp only [parityGroupoid, ordinarySimplicialObjectToNerve]
    apply ComposableArrows.ext₀
    change ((nerveMap ((AsSmall.down (C := SimplexCategory)).op ⋙ parityGroupoidObj)).app (op ⦋0⦌)
      ((nerveOpIso (AsSmall.{0} SimplexCategory)).inv.app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋0⦌))))).obj 0 = ⟨4⟩
    rw [nerveOpIso_inv_app]
    rfl
  have hqBase : simplicialJoinInr (Δ[0] : SSet.{0}) endpointPair.{0} ≫ q =
      SSet.const (SSet.yonedaEquiv (parityGroupoid.degree 0)) := by
    rw [hDeg0]
    dsimp only [q]
    have hNat : simplicialJoinInr (Δ[0] : SSet.{0}) endpointPair.{0} ≫
        simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (Δ[0] : SSet.{0})) pairIsoDiscrete.hom) =
        pairIsoDiscrete.hom ≫ simplicialJoinInr (Δ[0] : SSet.{0}) (nerve (Discrete (ULift.{0} Bool))) :=
      simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{0})) pairIsoDiscrete.hom
    calc
      simplicialJoinInr (Δ[0] : SSet.{0}) endpointPair.{0} ≫
          simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (Δ[0] : SSet.{0})) pairIsoDiscrete.hom) ≫ q0.val =
          (simplicialJoinInr (Δ[0] : SSet.{0}) endpointPair.{0} ≫
            simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (Δ[0] : SSet.{0})) pairIsoDiscrete.hom)) ≫ q0.val :=
        (Category.assoc _ _ _).symm
      _ = pairIsoDiscrete.hom ≫
          simplicialJoinInr (Δ[0] : SSet.{0}) (nerve (Discrete (ULift.{0} Bool))) ≫ q0.val := by
        rw [hNat, Category.assoc]
      _ = pairIsoDiscrete.hom ≫ nerveMap F := by rw [q0.property]
      _ = SSet.const (nerveVertex (⟨4⟩ : FinSetCat)) := by
        apply SSet.hom_ext
        rintro ⟨⟨n⟩⟩
        apply ConcreteCategory.hom_ext
        rintro ⟨b⟩
        refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {_ _} _ ↦ ?_)
        rfl
  have hqLim : IsLimitDiagram q :=
    isLimitDiagram_of_iso pairIsoDiscrete hLimDiag
  obtain ⟨f⟩ := exists_groupoidMatchingEdge_to_productCone parityGroupoid q hqBase hqLim
  have hTrunc :=
    ((isNEfficientGroupoid_iff_isTruncatedMorphism_of_productCone 1 parityGroupoid q hqBase hqLim f).1
      parityGroupoid_isOneEfficient).2
  exact ⟨hqBase, hqLim, f, by simpa using hTrunc⟩

example : SimplicialMap.IsCategoricalEquivalence
    (oneEfficientGroupoidNerveComparison FinSetCat) :=
  isCategoricalEquivalence_oneEfficientGroupoidNerveComparison FinSetCat

/-! ### 2. Discriminating negative control: delooping `B(ℤ/2ℤ)` in `FinSetCat` -/

private abbrev z2Carrier (n : ℕ) : Type 0 :=
  { c : Fin (n + 1) → Bool // c 0 = false }

private instance (n : ℕ) : Fintype (z2Carrier n) := by
  dsimp only [z2Carrier]
  infer_instance

private def z2Map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (c : z2Carrier n) : z2Carrier m :=
  ⟨fun i ↦ xor (c.1 (θ.toOrderHom 0)) (c.1 (θ.toOrderHom i)), Bool.xor_self _⟩

/-- The delooping simplicial object `B(ℤ/2ℤ)` in `FinSetCat`. -/
def deloopingZ2Obj : SimplicialObject FinSetCat where
  obj d := ⟨Fintype.card (z2Carrier d.unop.len)⟩
  map {m n} θ :=
    let em := Fintype.equivFin (z2Carrier m.unop.len)
    let en := Fintype.equivFin (z2Carrier n.unop.len)
    fun i ↦ en (z2Map θ.unop (em.symm i))
  map_id d := funext fun i ↦ by
    let e := Fintype.equivFin (z2Carrier d.unop.len)
    change e (z2Map (𝟙 d.unop) (e.symm i)) = i
    have h : z2Map (𝟙 d.unop) (e.symm i) = e.symm i := by
      apply Subtype.ext; funext j
      change xor ((e.symm i).1 0) ((e.symm i).1 j) = (e.symm i).1 j
      rw [(e.symm i).2]; exact Bool.false_xor _
    rw [h, Equiv.apply_symm_apply]
  map_comp {k m n} f g := funext fun i ↦ by
    let ek := Fintype.equivFin (z2Carrier k.unop.len)
    let em := Fintype.equivFin (z2Carrier m.unop.len)
    let en := Fintype.equivFin (z2Carrier n.unop.len)
    change en (z2Map (g.unop ≫ f.unop) (ek.symm i)) =
      en (z2Map g.unop (em.symm (em (z2Map f.unop (ek.symm i)))))
    rw [Equiv.symm_apply_apply]
    congr 1
    apply Subtype.ext; funext j
    change xor ((ek.symm i).1 (f.unop.toOrderHom (g.unop.toOrderHom 0)))
        ((ek.symm i).1 (f.unop.toOrderHom (g.unop.toOrderHom j))) =
      xor (xor ((ek.symm i).1 (f.unop.toOrderHom 0))
          ((ek.symm i).1 (f.unop.toOrderHom (g.unop.toOrderHom 0))))
        (xor ((ek.symm i).1 (f.unop.toOrderHom 0))
          ((ek.symm i).1 (f.unop.toOrderHom (g.unop.toOrderHom j))))
    cases (ek.symm i).1 (f.unop.toOrderHom 0) <;>
      cases (ek.symm i).1 (f.unop.toOrderHom (g.unop.toOrderHom 0)) <;>
      cases (ek.symm i).1 (f.unop.toOrderHom (g.unop.toOrderHom j)) <;> rfl

def deloopingZ2 : SimplicialObjectIn (nerve FinSetCat) :=
  ordinarySimplicialObjectToNerve deloopingZ2Obj

/-- `B(ℤ/2ℤ)` is a groupoid object in `nerve FinSetCat` (every face square with `S ∪ T = univ`
and `S ∩ T = {s}` is a pullback in `FinSetCat`). -/
theorem deloopingZ2_isGroupoidObject : IsGroupoidObject deloopingZ2 := by
  intro n S T s hUnion hInter
  dsimp only [deloopingZ2]
  rw [isLimitDiagram_faceSquareDiagram_nerve_iff]
  have hs : s ∈ S := (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).1
  have ht : s ∈ T := (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).2
  have hS : S.Nonempty := ⟨s, hs⟩
  have hT : T.Nonempty := ⟨s, ht⟩
  have hs0 : ({s} : Finset (Fin (n + 1))).Nonempty := Finset.singleton_nonempty s
  have hU : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨s, Finset.mem_univ s⟩
  let fS := faceSubHom.{0} (Finset.subset_univ S) hS hU
  let fT := faceSubHom.{0} (Finset.subset_univ T) hT hU
  let gS := faceSubHom.{0} (Finset.singleton_subset_iff.2 hs) hs0 hS
  let gT := faceSubHom.{0} (Finset.singleton_subset_iff.2 ht) hs0 hT
  have hComm : deloopingZ2Obj.map fS.op ≫ deloopingZ2Obj.map gS.op =
      deloopingZ2Obj.map fT.op ≫ deloopingZ2Obj.map gT.op := by
    rw [← deloopingZ2Obj.map_comp, ← deloopingZ2Obj.map_comp, ← op_comp, ← op_comp,
      faceSubHom_comp, faceSubHom_comp]
  have hUcard : (Finset.univ : Finset (Fin (n + 1))).card - 1 = n := by simp
  have heqVal {a b : ℕ} (h : a = b) (k : Fin (a + 1)) :
      ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom k).val = k.val := by
    subst h; rfl
  have hfS_eval (j : Fin ((S.card - 1) + 1)) :
      (fS.toOrderHom j).val = ((faceHom.{0} S hS).toOrderHom j).val := by
    have hcomp := congrArg (fun k : ⦋S.card - 1⦌ ⟶ ⦋n⦌ ↦ (k.toOrderHom j).val)
      (faceSubHom_comp_faceHom.{0} (Finset.subset_univ S) hS hU)
    rw [faceHom_univ] at hcomp
    calc
      (fS.toOrderHom j).val =
          ((eqToHom (congrArg SimplexCategory.mk hUcard)).toOrderHom (fS.toOrderHom j)).val :=
        (heqVal hUcard (fS.toOrderHom j)).symm
      _ = ((faceHom.{0} S hS).toOrderHom j).val := hcomp
  have hfT_eval (j : Fin ((T.card - 1) + 1)) :
      (fT.toOrderHom j).val = ((faceHom.{0} T hT).toOrderHom j).val := by
    have hcomp := congrArg (fun k : ⦋T.card - 1⦌ ⟶ ⦋n⦌ ↦ (k.toOrderHom j).val)
      (faceSubHom_comp_faceHom.{0} (Finset.subset_univ T) hT hU)
    rw [faceHom_univ] at hcomp
    calc
      (fT.toOrderHom j).val =
          ((eqToHom (congrArg SimplexCategory.mk hUcard)).toOrderHom (fT.toOrderHom j)).val :=
        (heqVal hUcard (fT.toOrderHom j)).symm
      _ = ((faceHom.{0} T hT).toOrderHom j).val := hcomp
  let jS : Fin ((S.card - 1) + 1) := Classical.choose ((range_faceHom.{0} S hS).symm.subset hs)
  have hjS : (faceHom.{0} S hS).toOrderHom jS = s :=
    Classical.choose_spec ((range_faceHom.{0} S hS).symm.subset hs)
  let jT : Fin ((T.card - 1) + 1) := Classical.choose ((range_faceHom.{0} T hT).symm.subset ht)
  have hjT : (faceHom.{0} T hT).toOrderHom jT = s :=
    Classical.choose_spec ((range_faceHom.{0} T hT).symm.subset ht)
  let eU := Fintype.equivFin (z2Carrier ((Finset.univ : Finset (Fin (n + 1))).card - 1))
  let eS := Fintype.equivFin (z2Carrier (S.card - 1))
  let eT := Fintype.equivFin (z2Carrier (T.card - 1))
  -- Given cocycles `cS` on `S` and `cT` on `T`, glue them at the unique overlap `s` and
  -- renormalize at vertex `0`!
  let glueRaw (cS : z2Carrier (S.card - 1)) (cT : z2Carrier (T.card - 1))
      (i : Fin (((Finset.univ : Finset (Fin (n + 1))).card - 1) + 1)) : Bool :=
    let i' : Fin (n + 1) := ⟨i.val, by omega⟩
    if hiS : i' ∈ S then
      xor (cS.1 jS) (cS.1 (Classical.choose ((range_faceHom.{0} S hS).symm.subset hiS)))
    else
      have hiT : i' ∈ T := (Finset.mem_union.1 (hUnion.symm ▸ Finset.mem_univ i')).resolve_left hiS
      xor (cT.1 jT) (cT.1 (Classical.choose ((range_faceHom.{0} T hT).symm.subset hiT)))
  let glue (cS : z2Carrier (S.card - 1)) (cT : z2Carrier (T.card - 1)) :
      z2Carrier ((Finset.univ : Finset (Fin (n + 1))).card - 1) :=
    ⟨fun i ↦ xor (glueRaw cS cT 0) (glueRaw cS cT i), Bool.xor_self _⟩
  have hglueS (cS : z2Carrier (S.card - 1)) (cT : z2Carrier (T.card - 1))
      (j : Fin ((S.card - 1) + 1)) :
      glueRaw cS cT (fS.toOrderHom j) = xor (cS.1 jS) (cS.1 j) := by
    have hlt : (fS.toOrderHom j).val < n + 1 := by
      rw [hfS_eval j]; exact ((faceHom.{0} S hS).toOrderHom j).isLt
    have hmem : (⟨(fS.toOrderHom j).val, hlt⟩ : Fin (n + 1)) ∈ S := by
      have : (⟨(fS.toOrderHom j).val, hlt⟩ : Fin (n + 1)) = (faceHom.{0} S hS).toOrderHom j :=
        Fin.ext (hfS_eval j)
      rw [this]; exact (range_faceHom.{0} S hS).subset ⟨j, rfl⟩
    dsimp only [glueRaw]
    rw [dite_eq_left hmem]
    apply congrArg (xor (cS.1 jS))
    apply congrArg cS.1
    apply (strictMono_faceHom.{0} S hS).injective
    exact (Classical.choose_spec ((range_faceHom.{0} S hS).symm.subset hmem)).trans
      (Fin.ext (hfS_eval j))
  have hglueT (cS : z2Carrier (S.card - 1)) (cT : z2Carrier (T.card - 1))
      (j : Fin ((T.card - 1) + 1)) :
      glueRaw cS cT (fT.toOrderHom j) = xor (cT.1 jT) (cT.1 j) := by
    have hlt : (fT.toOrderHom j).val < n + 1 := by
      rw [hfT_eval j]; exact ((faceHom.{0} T hT).toOrderHom j).isLt
    let i' : Fin (n + 1) := ⟨(fT.toOrderHom j).val, hlt⟩
    have hi'eq : i' = (faceHom.{0} T hT).toOrderHom j := Fin.ext (hfT_eval j)
    have hiT : i' ∈ T := hi'eq ▸ (range_faceHom.{0} T hT).subset ⟨j, rfl⟩
    dsimp only [glueRaw]
    by_cases hiS : i' ∈ S
    · rw [dite_eq_left hiS]
      have hi_eq_s : i' = s := Finset.mem_singleton.1 (hInter ▸ Finset.mem_inter.2 ⟨hiS, hiT⟩)
      have hj1 : Classical.choose ((range_faceHom.{0} S hS).symm.subset hiS) = jS :=
        (strictMono_faceHom.{0} S hS).injective
          ((Classical.choose_spec ((range_faceHom.{0} S hS).symm.subset hiS)).trans
            (hi_eq_s.trans hjS.symm))
      have hj2 : j = jT :=
        (strictMono_faceHom.{0} T hT).injective (hi'eq.symm.trans (hi_eq_s.trans hjT.symm))
      rw [hj1, hj2, Bool.xor_self, Bool.xor_self]
    · rw [dite_eq_right hiS]
      apply congrArg (xor (cT.1 jT))
      apply congrArg cT.1
      apply (strictMono_faceHom.{0} T hT).injective
      exact (Classical.choose_spec ((range_faceHom.{0} T hT).symm.subset hiT)).trans hi'eq
  have hxor_cancel (a b d : Bool) : xor (xor a b) (xor a d) = xor b d := by
    cases a <;> cases b <;> cases d <;> rfl
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hComm
    (fun c w ↦ eU (glue (eS.symm (c.fst w)) (eT.symm (c.snd w))))
    (fun c ↦ funext fun w ↦ by
      change eS (z2Map fS (eU.symm (eU (glue (eS.symm (c.fst w)) (eT.symm (c.snd w)))))) = c.fst w
      rw [Equiv.symm_apply_apply]
      apply eS.symm.injective
      rw [Equiv.symm_apply_apply]
      apply Subtype.ext; funext j
      change xor (xor (glueRaw _ _ 0) (glueRaw _ _ (fS.toOrderHom 0)))
          (xor (glueRaw _ _ 0) (glueRaw _ _ (fS.toOrderHom j))) = (eS.symm (c.fst w)).1 j
      rw [hxor_cancel, hglueS, hglueS, hxor_cancel, (eS.symm (c.fst w)).2, Bool.false_xor])
    (fun c ↦ funext fun w ↦ by
      change eT (z2Map fT (eU.symm (eU (glue (eS.symm (c.fst w)) (eT.symm (c.snd w)))))) = c.snd w
      rw [Equiv.symm_apply_apply]
      apply eT.symm.injective
      rw [Equiv.symm_apply_apply]
      apply Subtype.ext; funext j
      change xor (xor (glueRaw _ _ 0) (glueRaw _ _ (fT.toOrderHom 0)))
          (xor (glueRaw _ _ 0) (glueRaw _ _ (fT.toOrderHom j))) = (eT.symm (c.snd w)).1 j
      rw [hxor_cancel, hglueT, hglueT, hxor_cancel, (eT.symm (c.snd w)).2, Bool.false_xor])
    (fun c m hm1 hm2 ↦ funext fun w ↦ by
      apply eU.symm.injective
      rw [Equiv.symm_apply_apply]
      let u := eU.symm (m w)
      have hmS : z2Map fS u = eS.symm (c.fst w) := by
        have h1 := congrFun hm1 w
        change eS (z2Map fS u) = c.fst w at h1
        rw [← h1, Equiv.symm_apply_apply]
      have hmT : z2Map fT u = eT.symm (c.snd w) := by
        have h2 := congrFun hm2 w
        change eT (z2Map fT u) = c.snd w at h2
        rw [← h2, Equiv.symm_apply_apply]
      have hraw (i : Fin (((Finset.univ : Finset (Fin (n + 1))).card - 1) + 1)) :
          glueRaw (eS.symm (c.fst w)) (eT.symm (c.snd w)) i = xor (u.1 (fS.toOrderHom jS)) (u.1 i) := by
        let i' : Fin (n + 1) := ⟨i.val, by omega⟩
        by_cases hiS : i' ∈ S
        · obtain ⟨j, hj⟩ := (range_faceHom.{0} S hS).symm.subset hiS
          have hij : i = fS.toOrderHom j := Fin.ext (by rw [hfS_eval j, hj])
          rw [hij, hglueS, ← hmS]
          exact hxor_cancel _ _ _
        · have hiT : i' ∈ T := (Finset.mem_union.1 (hUnion.symm ▸ Finset.mem_univ i')).resolve_left hiS
          obtain ⟨j, hj⟩ := (range_faceHom.{0} T hT).symm.subset hiT
          have hij : i = fT.toOrderHom j := Fin.ext (by rw [hfT_eval j, hj])
          have hfST : fS.toOrderHom jS = fT.toOrderHom jT :=
            Fin.ext (by rw [hfS_eval, hfT_eval, hjS, hjT])
          rw [hij, hglueT, ← hmT, hfST]
          exact hxor_cancel _ _ _
      apply Subtype.ext; funext i
      change u.1 i = xor (glueRaw _ _ 0) (glueRaw _ _ i)
      rw [hraw 0, hraw i, hxor_cancel, u.2, Bool.false_xor]))

theorem deloopingZ2_isTwoEfficient : IsNEfficientGroupoid 2 deloopingZ2 :=
  (isNEfficientGroupoid_two_nerve_iff deloopingZ2Obj).2 deloopingZ2_isGroupoidObject

theorem deloopingZ2_isInfEfficient : IsEfficientGroupoid ⊤ deloopingZ2 :=
  (isEfficientGroupoid_top deloopingZ2).2 deloopingZ2_isGroupoidObject

/-- Discriminating negative witness (HTT Definition 6.4.3.1 & Example 6.4.3.3):
`B(ℤ/2ℤ)` is a `2`-efficient groupoid object in `nerve FinSetCat`, yet **not** `1`-efficient! -/
theorem deloopingZ2_not_oneEfficient : ¬ IsNEfficientGroupoid 1 deloopingZ2 := by
  intro h1
  dsimp only [deloopingZ2] at h1
  have hMono : JointlyMono₂ (deloopingZ2Obj.δ (1 : Fin 2)) (deloopingZ2Obj.δ (0 : Fin 2)) :=
    (isTruncatedObject_groupoidPairVertex_nerve_iff deloopingZ2Obj).1 (by simpa using h1.2)
  let e1 := Fintype.equivFin (z2Carrier 1)
  let cFalse : z2Carrier 1 := ⟨fun _ ↦ false, rfl⟩
  let cTrue : z2Carrier 1 := ⟨fun i ↦ decide (i = 1), rfl⟩
  have hne : cFalse ≠ cTrue := by
    intro h
    have := congrArg (fun c : z2Carrier 1 ↦ c.1 1) h
    exact Bool.noConfusion this
  let f : (⟨1⟩ : FinSetCat) ⟶ deloopingZ2Obj _⦋1⦌ := fun _ ↦ e1 cFalse
  let g : (⟨1⟩ : FinSetCat) ⟶ deloopingZ2Obj _⦋1⦌ := fun _ ↦ e1 cTrue
  have hSub0 : Subsingleton (z2Carrier 0) := ⟨fun a b ↦ Subtype.ext (funext fun i ↦ by
    have hi : i = 0 := Fin.eq_zero i; subst hi; exact a.2.trans b.2.symm)⟩
  have hSubFin0 : Subsingleton (Fin (deloopingZ2Obj _⦋0⦌).card) :=
    (Fintype.equivFin (z2Carrier 0)).symm.injective.subsingleton
  have hfg : f = g := hMono.right_cancellation f g
    (funext fun _ ↦ Subsingleton.elim _ _)
    (funext fun _ ↦ Subsingleton.elim _ _)
  exact hne (e1.injective (congrFun hfg 0))

end

end HigherToposTheory.Examples.EfficientGroupoidRelations
