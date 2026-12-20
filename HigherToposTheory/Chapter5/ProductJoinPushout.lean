module

public import HigherToposTheory.Chapter4.FatJoin
import HigherToposTheory.Chapter4.FatJoinFibres
import HigherToposTheory.Chapter4.ConcreteJoin
import HigherToposTheory.Chapter4.FatJoinGeneral
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.CategoricalProducts
import LeanFormalizations.Quasicategories.CategoricalPushoutSpanEquivalences
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# The product–join comparison

[HTT Lemma 5.2.8.20, April 2017, printed p. 375](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=393).
The map `K × (A ⋆ B) ⟶ (K × A) ⋆ B` keeps the cut and restricts the `K`-simplex
to the left block. The corresponding fat-join square is an actual pushout.
Left proper gluing and the fat-to-ordinary comparison give the categorical equivalence
from the actual ordinary pushout to `(K × A) ⋆ B`. This is the comparison used in
HTT 5.2.8.22. The homotopy-pushout statement still requires the Joyal model structure
and the general pushout theorem from [Book #860](https://github.com/higher-category-formalization/higher-topos-theory/pull/860).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SimplexCategory
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section OrdinaryCollapse

open DiagramDecomposition
open DiagramDecompositionRetraction.Assembly (Shape BlockOperator PulledCut castOrdinal)

private def prefixFace (s : Shape) {p n : ℕ} (hp : s.frontCount = p + 1)
    (hs : s.total = n + 1) : ⦋p⦌ ⟶ ⦋n⦌ :=
  mkHom ((castOrdinal hs).comp
    ((Fin.castAddOrderEmb s.backCount).toOrderHom.comp (castOrdinal hp.symm)))

private theorem prefix_naturality {a b : Shape} {p q m n : ℕ}
    (hp : a.frontCount = p + 1) (hq : b.frontCount = q + 1)
    (ha : a.total = m + 1) (hb : b.total = n + 1)
    (f : BlockOperator a b) (α : ⦋m⦌ ⟶ ⦋n⦌)
    (hf : f.toOrderHom = (castOrdinal hb.symm).comp (α.toOrderHom.comp (castOrdinal ha))) :
    prefixFace a hp ha ≫ α =
      mkHom ((castOrdinal hq).comp (f.front.comp (castOrdinal hp.symm))) ≫ prefixFace b hq hb := by
  ext i
  have hi := congrArg (fun g ↦ (g (Fin.castAdd a.backCount (Fin.cast hp.symm i))).val) hf
  rw [BlockOperator.toOrderHom_front] at hi
  exact hi.symm

private def addPrefix {K A B : SSet.{u}} {n : ℕ} (s : Shape) (hs : s.total = n + 1)
    (k : K _⦋n⦌) (x : JoinData A B s) : JoinData (K ⊗ A) B s :=
  match s with
  | .leftOnly _ => (K.map (prefixFace _ rfl hs).op k, x)
  | .rightOnly _ => x
  | .mixed _ _ => ((K.map (prefixFace _ rfl hs).op k, x.1), x.2)

private theorem addPrefix_naturality {K A B : SSet.{u}} {m n : ℕ} {a b : Shape}
    (ha : a.total = m + 1) (hb : b.total = n + 1)
    (f : BlockOperator a b) (α : ⦋m⦌ ⟶ ⦋n⦌)
    (hf : f.toOrderHom = (castOrdinal hb.symm).comp (α.toOrderHom.comp (castOrdinal ha)))
    (k : K _⦋n⦌) (x : JoinData A B b) :
    addPrefix a ha (K.map α.op k) (joinAct f x) = joinAct f (addPrefix b hb k x) := by
  have key {p q : ℕ} (hp : a.frontCount = p + 1) (hq : b.frontCount = q + 1) :
      K.map (prefixFace a hp ha).op (K.map α.op k) =
        K.map (mkHom ((castOrdinal hq).comp (f.front.comp (castOrdinal hp.symm)))).op
          (K.map (prefixFace b hq hb).op k) := by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      prefix_naturality hp hq ha hb f α hf]
  cases a <;> cases b
  all_goals
    first
    | exact Fin.elim0 (f.front 0)
    | exact Fin.elim0 (f.back 0)
    | rfl
    | exact Prod.ext (key rfl rfl) rfl
    | exact Prod.ext (Prod.ext (key rfl rfl) rfl) rfl

private def concreteCollapse (K A B : SSet.{u}) :
    K ⊗ concreteJoin A B ⟶ concreteJoin (K ⊗ A) B where
  app _ := ↾fun ⟨k, t⟩ ↦ ⟨t.shape, t.size, addPrefix t.shape t.size k t.data⟩
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨k, t⟩
    let p := PulledCut.canonical ((castOrdinal t.size.symm).comp f.unop.toOrderHom)
      (Nat.zero_lt_succ e.unop.len)
    change (⟨p.shape, p.total, addPrefix p.shape p.total (K.map f k)
      (joinAct p.operator t.data)⟩ : (joinFamily (K ⊗ A) B).Simplex _) =
      ⟨p.shape, p.total, joinAct p.operator (addPrefix t.shape t.size k t.data)⟩
    congr 1
    exact addPrefix_naturality p.total t.size p.operator f.unop p.realizes k t.data

/-- Collapse the product with an ordinary join by keeping the cut and using
the product parameter only on the left block. -/
def productJoinCollapse (K A B : SSet.{u}) :
    K ⊗ simplicialJoin A B ⟶ simplicialJoin (K ⊗ A) B :=
  (K ◁ concreteJoinComparison A B) ≫ concreteCollapse K A B ≫
    inv (concreteJoinComparison (K ⊗ A) B)

/-- The collapse on the left summand keeps both coordinates. -/
@[reassoc]
theorem productJoinCollapse_inl (K A B : SSet.{u}) :
    (K ◁ simplicialJoinInl A B) ≫ productJoinCollapse K A B =
      simplicialJoinInl (K ⊗ A) B := by
  have h : (K ◁ concreteJoinInl) ≫ concreteCollapse K A B = concreteJoinInl := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨k, a⟩
    change (⟨.leftOnly n.unop.len, rfl, (K.map (prefixFace _ rfl rfl).op k, a)⟩ :
      (joinFamily (K ⊗ A) B).Simplex _) = ⟨.leftOnly n.unop.len, rfl, (k, a)⟩
    have hp : prefixFace (.leftOnly n.unop.len) rfl rfl = 𝟙 (⦋n.unop.len⦌) := by
      ext i
      rfl
    rw [hp, op_id, Functor.map_id_apply]
  rw [productJoinCollapse, ← whiskerLeft_comp_assoc, simplicialJoinInl_concreteJoinComparison,
    reassoc_of% h, concreteJoinInl_comp_inv]

/-- The collapse on the right summand is the projection to `B` followed by its inclusion. -/
@[reassoc]
theorem productJoinCollapse_inr (K A B : SSet.{u}) :
    (K ◁ simplicialJoinInr A B) ≫ productJoinCollapse K A B =
      snd K B ≫ simplicialJoinInr (K ⊗ A) B := by
  have h : (K ◁ concreteJoinInr) ≫ concreteCollapse K A B = snd K B ≫ concreteJoinInr := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨k, b⟩
    rfl
  rw [productJoinCollapse, ← whiskerLeft_comp_assoc, simplicialJoinInr_concreteJoinComparison,
    reassoc_of% h, concreteJoinInr_comp_inv]

end OrdinaryCollapse

section FatPushout

variable (K A B : SSet.{u})

/-- Reassociate the cylinder coordinates `(k, ((a, b), t))` as `(((k, a), b), t)`. -/
private def cylinderAssoc :
    K ⊗ ((A ⊗ B) ⊗ Δ[1]) ≅ (((K ⊗ A) ⊗ B) ⊗ Δ[1]) :=
  (α_ K (A ⊗ B) Δ[1]).symm ≪≫ (tensorRight Δ[1]).mapIso (α_ K A B).symm

private theorem lowerPushout :
    IsPushout (SSet.ι₀ : (K ⊗ A) ⊗ B ⟶ _) (fst (K ⊗ A) B)
      ((cylinderAssoc K A B).inv ≫ (K ◁ pushout.inl (SSet.ι₀ : A ⊗ B ⟶ _) (fst A B)))
      (K ◁ pushout.inr (SSet.ι₀ : A ⊗ B ⟶ _) (fst A B)) := by
  refine ((tensorLeft K).map_isPushout (IsPushout.of_hasPushout
    (SSet.ι₀ : A ⊗ B ⟶ _) (fst A B))).of_iso
    (α_ K A B).symm (cylinderAssoc K A B) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rfl
  · simp only [Iso.refl_hom, Category.comp_id]
    rfl
  · simp
  · simp

private def lowerIso : K ⊗ fatJoinLower A B ≅ fatJoinLower (K ⊗ A) B :=
  (lowerPushout K A B).isoPushout

@[reassoc]
private theorem lowerIso_inl :
    (K ◁ pushout.inl (SSet.ι₀ : A ⊗ B ⟶ _) (fst A B)) ≫ (lowerIso K A B).hom =
      (cylinderAssoc K A B).hom ≫ pushout.inl (SSet.ι₀ : (K ⊗ A) ⊗ B ⟶ _) (fst (K ⊗ A) B) := by
  rw [← cancel_epi (cylinderAssoc K A B).inv, ← Category.assoc, Iso.inv_hom_id_assoc]
  exact (lowerPushout K A B).inl_isoPushout_hom

@[reassoc]
private theorem lowerIso_inr :
    (K ◁ pushout.inr (SSet.ι₀ : A ⊗ B ⟶ _) (fst A B)) ≫ (lowerIso K A B).hom =
      pushout.inr (SSet.ι₀ : (K ⊗ A) ⊗ B ⟶ _) (fst (K ⊗ A) B) :=
  (lowerPushout K A B).inr_isoPushout_hom

private theorem upperEnd_lowerIso :
    (K ◁ fatJoinUpperEnd A B) ≫ (lowerIso K A B).hom =
      (α_ K A B).inv ≫ fatJoinUpperEnd (K ⊗ A) B := by
  rw [fatJoinUpperEnd, whiskerLeft_comp, Category.assoc, lowerIso_inl, ← Category.assoc]
  rfl

private theorem upperPushout :
    IsPushout (K ◁ fatJoinUpperEnd A B) (K ◁ snd A B)
      (K ◁ pushout.inl (fatJoinUpperEnd A B) (snd A B)) (K ◁ fatJoinInr A B) :=
  (tensorLeft K).map_isPushout (IsPushout.of_hasPushout _ _)

private theorem fatCollapse_condition :
    (K ◁ fatJoinUpperEnd A B) ≫ (lowerIso K A B).hom ≫ pushout.inl _ _ =
      (K ◁ snd A B) ≫ snd K B ≫ fatJoinInr (K ⊗ A) B := by
  rw [← Category.assoc, upperEnd_lowerIso, Category.assoc, pushout.condition]
  rfl

/-- The fat-join collapse reassociates the cylinder, keeps `K × A`, and projects
`K × B` onto `B`. -/
def productFatJoinCollapse : K ⊗ fatJoin A B ⟶ fatJoin (K ⊗ A) B :=
  (upperPushout K A B).desc ((lowerIso K A B).hom ≫ pushout.inl _ _)
    (snd K B ≫ fatJoinInr (K ⊗ A) B) (fatCollapse_condition K A B)

@[reassoc]
private theorem pushoutInl_productFatJoinCollapse :
    (K ◁ pushout.inl (fatJoinUpperEnd A B) (snd A B)) ≫ productFatJoinCollapse K A B =
      (lowerIso K A B).hom ≫ pushout.inl _ _ :=
  (upperPushout K A B).inl_desc _ _ _

/-- The fat-join collapse retains the product on the left summand. -/
@[reassoc]
theorem productFatJoinCollapse_inl :
    (K ◁ fatJoinInl A B) ≫ productFatJoinCollapse K A B = fatJoinInl (K ⊗ A) B := by
  rw [fatJoinInl, whiskerLeft_comp, Category.assoc, pushoutInl_productFatJoinCollapse,
    lowerIso_inr_assoc, fatJoinInl]

/-- The fat-join collapse on the right summand is projection followed by inclusion. -/
@[reassoc]
theorem productFatJoinCollapse_inr :
    (K ◁ fatJoinInr A B) ≫ productFatJoinCollapse K A B = snd K B ≫ fatJoinInr (K ⊗ A) B :=
  (upperPushout K A B).inr_desc _ _ _

/-- The left square of Lurie's proof is the actual pushout of `K × (A ⋄ B) ← K × B → B`. -/
theorem isPushout_productFatJoinCollapse :
    IsPushout (K ◁ fatJoinInr A B) (snd K B)
      (productFatJoinCollapse K A B) (fatJoinInr (K ⊗ A) B) := by
  apply IsPushout.of_top _ (productFatJoinCollapse_inr K A B) (upperPushout K A B)
  refine (IsPushout.of_hasPushout (fatJoinUpperEnd (K ⊗ A) B) (snd (K ⊗ A) B)).of_iso'
    (α_ K A B).symm (lowerIso K A B) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (upperEnd_lowerIso K A B).symm
  · simp only [Iso.refl_hom, Category.comp_id]
    rfl
  · simpa only [Iso.refl_hom, Category.comp_id] using
      (pushoutInl_productFatJoinCollapse K A B).symm
  · simp [fatJoinInr]

end FatPushout

section Comparison

variable (K A B : SSet.{u})

/-- The square from the fat-join collapse to the ordinary collapse commutes on the actual maps. -/
@[reassoc]
theorem productFatJoinCollapse_comparison :
    productFatJoinCollapse K A B ≫ fatJoinComparison (K ⊗ A) B =
      (K ◁ fatJoinComparison A B) ≫ productJoinCollapse K A B := by
  let q := isPushout_productFatJoinCollapse K A B
  let d := q.desc ((K ◁ fatJoinComparison A B) ≫ productJoinCollapse K A B)
    (simplicialJoinInr (K ⊗ A) B) (by
      rw [← whiskerLeft_comp_assoc, fatJoinInr_comparison, productJoinCollapse_inr])
  -- The induced map out of the fat pushout is determined by its two fat-join inclusions.
  have hd : d = fatJoinComparison (K ⊗ A) B := by
    apply eq_fatJoinComparison_of_inl_inr
    · rw [← productFatJoinCollapse_inl K A B, Category.assoc]
      rw [show productFatJoinCollapse K A B ≫ d = _ from q.inl_desc _ _ _, ← whiskerLeft_comp_assoc,
        fatJoinInl_comparison, productJoinCollapse_inl]
    · exact q.inr_desc _ _ _
  rw [← hd]
  exact q.inl_desc _ _ _

/-- The canonical map from the actual pushout of `K × (A ⋆ B) ← K × B → B`
to the join `(K × A) ⋆ B`. -/
def productJoinPushoutComparison :
    pushout (K ◁ simplicialJoinInr A B) (snd K B) ⟶ simplicialJoin (K ⊗ A) B :=
  pushout.desc (productJoinCollapse K A B) (simplicialJoinInr (K ⊗ A) B)
    (productJoinCollapse_inr K A B)

/-- The canonical map restricts to the original product–join collapse. -/
@[reassoc]
theorem inl_productJoinPushoutComparison :
    pushout.inl (K ◁ simplicialJoinInr A B) (snd K B) ≫ productJoinPushoutComparison K A B =
      productJoinCollapse K A B :=
  pushout.inl_desc _ _ _

/-- The canonical map restricts to the original right join inclusion on `B`. -/
@[reassoc]
theorem inr_productJoinPushoutComparison :
    pushout.inr (K ◁ simplicialJoinInr A B) (snd K B) ≫ productJoinPushoutComparison K A B =
      simplicialJoinInr (K ⊗ A) B :=
  pushout.inr_desc _ _ _

private theorem mono_productInclusion {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    Mono (K ◁ i) := by
  change Mono ((tensorLeft K).map i)
  exact inferInstance

/-- The attaching map in the original product–join square is a monomorphism. -/
theorem mono_productJoinInr : Mono (K ◁ simplicialJoinInr A B) := by
  have : Mono (simplicialJoinInr A B) :=
    (LeanFormalizations.Quasicategories.isPullback_simplicialJoinInr_color A B).mono_fst_of_mono
  exact mono_productInclusion K (simplicialJoinInr A B)

/-- The actual ordinary pushout compares to `(K × A) ⋆ B` by a categorical equivalence. -/
theorem categoricalEquivalences_productJoinPushoutComparison :
    SSet.categoricalEquivalences (productJoinPushoutComparison K A B) := by
  let f := K ◁ fatJoinInr A B
  let g := K ◁ simplicialJoinInr A B
  let p := snd K B
  have : Mono f := mono_productInclusion K (fatJoinInr A B)
  have : Mono g := mono_productJoinInr K A B
  have w : f ≫ (K ◁ fatJoinComparison A B) = 𝟙 _ ≫ g := by
    rw [Category.id_comp, ← whiskerLeft_comp, fatJoinInr_comparison]
  let m := pushout.map f p g p (K ◁ fatJoinComparison A B) (𝟙 B) (𝟙 (K ⊗ B)) w (by simp)
  have hm : SSet.categoricalEquivalences m :=
    SSet.categoricalEquivalences_pushout_map_of_mono_left f p g p
      (𝟙 _) (K ◁ fatJoinComparison A B) (𝟙 B) w (by simp)
      (SSet.categoricalEquivalences.id_mem _)
      ((categoricalEquivalences_fatJoinComparison A B).whiskerLeft K)
      (SSet.categoricalEquivalences.id_mem _)
  let e := (isPushout_productFatJoinCollapse K A B).isoPushout
  have h : m ≫ productJoinPushoutComparison K A B =
      e.inv ≫ fatJoinComparison (K ⊗ A) B := by
    apply pushout.hom_ext
    · dsimp only [m, e, pushout.map]
      rw [pushout.inl_desc_assoc, Category.assoc, inl_productJoinPushoutComparison,
        IsPushout.inl_isoPushout_inv_assoc, productFatJoinCollapse_comparison]
    · dsimp only [m, e, pushout.map]
      rw [pushout.inr_desc_assoc, Category.id_comp, inr_productJoinPushoutComparison,
        IsPushout.inr_isoPushout_inv_assoc, fatJoinInr_comparison]
  refine SSet.categoricalEquivalences.of_precomp m _ hm ?_
  rw [h]
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso e.inv)
    (categoricalEquivalences_fatJoinComparison (K ⊗ A) B)

/-- The same comparison in the Book's categorical-equivalence predicate. -/
theorem isCategoricalEquivalence_productJoinPushoutComparison :
    SimplicialMap.IsCategoricalEquivalence (productJoinPushoutComparison K A B) :=
  SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_productJoinPushoutComparison K A B)

end Comparison

end

end HigherToposTheory
