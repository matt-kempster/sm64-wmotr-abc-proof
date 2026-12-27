(** Input profiles and finite budgets, reproduced by docs/turn_budget.py.
    The conclusion uses the JP and US generated direction tables. *)
From Coq Require Import List ZArith.
From PSS.Proofs Require Import TurnEnvelope TurnBudget.
Import ListNotations.
Module TurnSites.
Import TurnEnvelope TurnBudget.
Local Open Scope Z_scope.
Definition bend := make (-26500) (-24500) 61 (1) (1) 1415
 [-1389;-1375;-1357;-1336;-1312;-1284;-1254;-1220;-1184;-1144;
  -1102;-1058;-1010;-959;-907;-852;-796;-738;-678;-616;
  -553;-488;-422;-356;-288;-220;-151;-82;-13;59;
  128;197;266;334;401;467;532;595;658;718;
  777;834;889;942;993;1043;1088;1131;1172;1209;
  1244;1275;1304;1329;1351;1370;1386;1398;1407;1413;
  1415;1415].
Definition paired := make (-25856) (-25169) 62 (1) (1) 1415
 [-1403;-1393;-1379;-1362;-1342;-1318;-1292;-1262;-1229;-1193;
  -1154;-1113;-1069;-1022;-973;-922;-868;-810;-752;-693;
  -631;-569;-504;-439;-373;-305;-237;-168;-99;-30;
  40;109;178;249;317;384;450;516;580;642;
  703;763;820;876;929;980;1029;1076;1119;1162;
  1200;1235;1268;1297;1323;1346;1366;1382;1395;1405;
  1411;1414;1415].
Definition arch := make (-25080) (-24069) 51 (1) (1) 1415
 [-1412;-1407;-1398;-1387;-1371;-1353;-1331;-1306;-1278;-1246;
  -1211;-1174;-1134;-1091;-1046;-998;-948;-895;-840;-783;
  -725;-664;-602;-539;-474;-406;-339;-271;-203;-134;
  -65;5;74;143;212;281;348;415;481;546;
  609;673;733;792;848;903;955;1005;1053;1098;
  1140;1180].
Definition post := make (-24602) (-24602) 54 (1) (1) 1415
 [-1414;-1412;-1406;-1398;-1386;-1370;-1352;-1329;-1304;-1275;
  -1244;-1209;-1172;-1132;-1089;-1043;-995;-944;-892;-837;
  -780;-721;-660;-596;-533;-468;-402;-335;-267;-198;
  -129;-60;9;79;148;217;285;353;419;487;
  552;615;677;737;795;852;906;958;1008;1056;
  1101;1143;1182;1219;1253].
Definition archZ := make (-25080) (-24069) 51 (0) (1) 1001
 [-672;-635;-596;-556;-515;-471;-427;-382;-336;-290;
  -242;-195;-146;-98;-49;0;50;99;147;196;
  243;292;339;385;429;473;516;557;597;636;
  673;709;742;774;805;833;859;884;906;926;
  943;958;971;982;990;996;999;1000;1000;1000;
  1000;1000].
Definition postZ := make (-24602) (-24602) 54 (0) (1) 1001
 [-709;-673;-636;-598;-558;-516;-474;-430;-385;-339;
  -291;-244;-196;-148;-99;-50;-1;48;97;146;
  194;242;289;336;382;427;472;515;556;596;
  635;672;708;741;774;804;832;858;882;904;
  924;942;958;971;982;990;996;999;1000;1000;
  1000;1000;1000;1000;1000].
Lemma bend_ok : valid bend. Proof. apply ready. vm_compute. reflexivity. Qed.
Lemma paired_ok : valid paired. Proof. apply ready. vm_compute. reflexivity. Qed.
Lemma arch_ok : valid arch. Proof. apply ready. vm_compute. reflexivity. Qed.
Lemma post_ok : valid post. Proof. apply ready. vm_compute. reflexivity. Qed.

Lemma bend56 : dual bend 56 36 512 0 56 (141038000).
Proof. apply checked; [exact bend_ok|vm_compute;reflexivity]. Qed.
Lemma bend58 : dual bend 58 36 512 0 58 (290064672).
Proof. apply checked; [exact bend_ok|vm_compute;reflexivity]. Qed.
Lemma paired56 : dual paired 56 36 512 0 56 (83421842).
Proof. apply checked; [exact paired_ok|vm_compute;reflexivity]. Qed.
Lemma paired61 : dual paired 61 36 512 0 61 (333660840).
Proof. apply checked; [exact paired_ok|vm_compute;reflexivity]. Qed.
Lemma arch32 : dual arch 32 200 274 20 73 (-300012696).
Proof. apply checked; [exact arch_ok|vm_compute;reflexivity]. Qed.
Lemma arch34 : dual arch 34 230 274 20 73 (-267227052).
Proof. apply checked; [exact arch_ok|vm_compute;reflexivity]. Qed.
Lemma arch35 : dual arch 35 260 274 20 73 (-259567182).
Proof. apply checked; [exact arch_ok|vm_compute;reflexivity]. Qed.
Lemma post37 : dual post 37 270 274 20 73 (-247734006).
Proof. apply checked; [exact post_ok|vm_compute;reflexivity]. Qed.
Lemma archZ_ok : valid archZ. Proof. apply ready. vm_compute. reflexivity. Qed.
Lemma postZ_ok : valid postZ. Proof. apply ready. vm_compute. reflexivity. Qed.
Lemma archZ34 : dual archZ 34 0 512 0 34 (228126768).
Proof. apply checked; [exact archZ_ok|vm_compute;reflexivity]. Qed.
Lemma archZslow : dual archZ 51 0 195 0 51 (455152172).
Proof. apply checked; [exact archZ_ok|vm_compute;reflexivity]. Qed.
Lemma archZmid : dual archZ 51 0 270 0 51 (604934672).
Proof. apply checked; [exact archZ_ok|vm_compute;reflexivity]. Qed.
Lemma archfast : dual arch 51 270 512 35 51 (-256470214).
Proof. apply checked; [exact arch_ok|vm_compute;reflexivity]. Qed.
Lemma postZ34 : dual postZ 34 0 512 0 34 (149272480).
Proof. apply checked; [exact postZ_ok|vm_compute;reflexivity]. Qed.
Lemma postZslow : dual postZ 54 0 195 0 54 (484784408).
Proof. apply checked; [exact postZ_ok|vm_compute;reflexivity]. Qed.
Lemma postZmid : dual postZ 54 0 270 0 54 (644039408).
Proof. apply checked; [exact postZ_ok|vm_compute;reflexivity]. Qed.
Lemma postfast : dual post 54 270 512 35 54 (-220643810).
Proof. apply checked; [exact post_ok|vm_compute;reflexivity]. Qed.
End TurnSites.
